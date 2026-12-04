import * as fs from "fs";
import * as path from "path";
import { execSync } from "child_process";

import { fileURLToPath } from 'url';
const __dirname = path.dirname(fileURLToPath(import.meta.url));

import { checkAssembly, parseArgv, workflowLoadPackageSrc } from "./workflows.js";
import { Monomorphizer } from "../backend/asmprocess/monomorphize.js";
import { ASMToIRConverter } from "../backend/asmprocess/flatten.js";
import { CPPEmitter } from "../backend/ircemit/cppemit.js";
import { Status } from "./status_output.js"
import { IRAssembly } from "../backend/irdefs/irassembly.js";
import { PackageInfo } from "../frontend/build_decls.js";

const jsondir = path.join(__dirname, "../../json/");
const runcppdir = path.join(__dirname, "../../runcpp/");

const [fullargs, mainns, outdir, emitir, packages] = parseArgv("cppout", ...process.argv);

function buildExeCode(ircode: IRAssembly, outname: string) {
    Status.output("Emitting CPP code...\n");
    const cppcode = CPPEmitter.createEmitter(ircode);
    const maincode = cppcode.emitForCommandLine(`${mainns}`);
    if(maincode === undefined) {
        Status.error(`Could not find invoke or task for key ${mainns}::main or ${mainns}::Main\n`);
        return;
    }

    Status.output("    Writing CPP code to disk...\n");
    const nndir = path.normalize(outname);
    try {
        const hname = path.join(nndir, `app.h`);
        fs.writeFileSync(hname, maincode[0]);

        const cname = path.join(nndir, `app.cpp`);
        fs.writeFileSync(cname, maincode[1]);
    }
    catch(e) {      
        Status.error("Failed to write output files!\n");
    }

    Status.output(`    Code generation successful -- CPP emitted to ${nndir}\n\n`);
}

function moveRuntimeFiles(buildlevel: "testing" | "release", outname: string, packageinfos: PackageInfo[]) {
    Status.output("    Copying CPP runtime support...\n");
    const nndir = path.normalize(outname);

    if(packageinfos.length !== 0) {
        //TODO: wire this feature in
        Status.error("Packages detected, but this feature is not yet implemented!\n");
        process.exit(1);
    }

    const makefile = emitCommandLineMakefile(buildlevel);
    try {
        const runjsonpath = path.join(nndir, "json/");
        const runcppdstpath = path.join(nndir, "runcpp/");
        
        fs.mkdirSync(runjsonpath, {recursive: true});
        execSync(`cp -R ${jsondir}* ${runjsonpath}`);

        fs.mkdirSync(runcppdstpath, {recursive: true});
        execSync(`cp -R ${runcppdir}* ${runcppdstpath}`);

        fs.writeFileSync(path.join(nndir, "Makefile"), makefile);
    }
    catch(e) {
        Status.error("Failed to copy runtime files!\n");
    }
}

function emitCommandLineMakefile(optlevel: "testing" | "release"): string {
    return 'MAKE_PATH=$(realpath $(dir $(lastword $(MAKEFILE_LIST))))\n' +
        'SRC_DIR=$(MAKE_PATH)/runcpp/\n' + 
        'CORE_SRC_DIR=$(SRC_DIR)core/\n' +
        'RUNTIME_SRC_DIR=$(SRC_DIR)runtime/\n' +
        'ALLOC_SRC_DIR=$(RUNTIME_SRC_DIR)allocator/\n' +
        'UTILS_SRC_DIR=$(RUNTIME_SRC_DIR)utils/\n' +
        'OBJ_DIR=$(MAKE_PATH)/obj/\n' +
        '\n' +
        'JSON_INCLUDES=-I $(MAKE_PATH)/json/\n' +
        '\n' +
        '#testing is default, for another flavor : make BUILD=release or debug\n' +
        `BUILD := ${optlevel}\n\n` + 
        'CPP_STDFLAGS=-Wall -Wextra -Wno-unused-parameter -Wno-unused-variable -Wno-unused-but-set-variable -Wuninitialized -Werror -std=gnu++23 -fno-omit-frame-pointer -fno-exceptions -fno-rtti -fno-strict-aliasing -fno-stack-protector\n' + 
        'LINKAGE=-lboost_regex -licuuc -licui18n -licudata -luring -lssl -lcrypto\n' +
        'CPPFLAGS_OPT.testing=-O0 -g -ggdb -fsanitize=address --param asan-stack=0\n' +
        'CPPFLAGS_OPT.testingopt=-O1 -g -ggdb -fsanitize=address --param asan-stack=0\n' +
        'CPPFLAGS_OPT.profile=-O2 -g -ggdb -flto=auto -ftree-vectorize -march=native -Wno-array-bounds -Wno-stringop-overflow\n' +
        'CPPFLAGS_OPT.release=-O2 -g -ggdb -flto=auto -ftree-vectorize -march=native -Wno-array-bounds -Wno-stringop-overflow\n' +
        'CPPFLAGS=${CPPFLAGS_OPT.${BUILD}} ${CPP_STDFLAGS}\n\n' +
        'HEADERS=$(wildcard $(SRC_DIR)*.h) $(wildcard $(CORE_SRC_DIR)*.h) $(wildcard $(RUNTIME_SRC_DIR)*.h) $(wildcard $(ALLOC_SRC_DIR)*.h) $(wildcard $(UTILS_SRC_DIR)*.h)\n' +
        'CPP=$(wildcard $(SRC_DIR)*.cpp) $(wildcard $(CORE_SRC_DIR)*.cpp) $(wildcard $(RUNTIME_SRC_DIR)*.cpp) $(wildcard $(ALLOC_SRC_DIR)*.cpp) $(wildcard $(UTILS_SRC_DIR)*.cpp)\n' +
        'OBJS=$(patsubst $(MAKE_PATH)/%.cpp,$(OBJ_DIR)%.o,$(MAKE_PATH)/app.cpp $(CPP))\n' +
        '\n' +
        'MAKEFLAGS += -j8\n' +
        '\n' +
        'all: $(MAKE_PATH)/app\n' +
        '\n' +
        '$(MAKE_PATH)/app: $(OBJS)\n' +
        '\tg++ $(CPPFLAGS) -o $(MAKE_PATH)/app $(OBJS) $(LINKAGE)\n' +
        '\n' +
        '$(OBJ_DIR)%.o: $(MAKE_PATH)/%.cpp $(HEADERS) $(MAKE_PATH)/app.h\n' +
        '\t@mkdir -p $(dir $@)\n' +
        '\tg++ $(CPPFLAGS) $(JSON_INCLUDES) $(DFLAGS) -c $< -o $@\n' +
        '\n' +
        'clean:\n' +
	    '\trm -rf $(MAKE_PATH)/app $(OBJ_DIR)\n';
}

function emitAssemblyIR(ircode: IRAssembly, outname: string) {
    Status.output("Emitting IR code...\n");
    const maincode = ircode.jsonEmit();

    Status.output("    Writing IR code to disk...\n");
    const nndir = path.normalize(outname);
    try {
        const hname = path.join(nndir, `assembly.json`);
        const contents = JSON.stringify(maincode, null, 4);
        
        fs.writeFileSync(hname, contents);
    }
    catch(e) {      
        Status.error("Failed to write output files!\n");
    }

    Status.output(`    Assembly IR generation successful -- IR emitted to ${nndir}\n\n`);
}

//////////////////////////////
Status.enable();

const packageinfos = workflowLoadPackageSrc(packages);
if(packageinfos === undefined) {
    Status.error("Failed to load package information!\n");
    process.exit(1);
}

const packagesrcs = packageinfos.flatMap(pkg => pkg.bosquesrc);
const asm = checkAssembly([...fullargs, ...packagesrcs]);
if(asm === undefined) {
    process.exit(1);
}

Status.output(`-- CPP output directory: ${outdir}\n\n`);

fs.rmSync(outdir, { recursive: true, force: true });
fs.mkdirSync(outdir);

Status.output("Monomorphizing code...\n");
const iim = Monomorphizer.computeExecutableInstantiations(asm, [mainns]);

Status.output("Generating IR code...\n");
const ircode = ASMToIRConverter.generateIR(asm, iim, undefined);

if(emitir) {
    emitAssemblyIR(ircode, outdir);
}

buildExeCode(ircode, outdir);
moveRuntimeFiles("testing", outdir, packageinfos);

Status.output("All done!\n");