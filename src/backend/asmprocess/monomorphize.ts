import assert from "node:assert";

import { AbstractCollectionTypeDecl, AbstractNominalTypeDecl, AgentDecl, APIDecl, APIDeniedTypeDecl, APIErrorTypeDecl, APIDroppedTypeDecl, APIRejectedTypeDecl, APIResultTypeDecl, APISuccessTypeDecl, Assembly, ConceptTypeDecl, ConstMemberDecl, DatatypeMemberEntityTypeDecl, DatatypeTypeDecl, EntityTypeDecl, EnumTypeDecl, EnvironmentVariableInformation, EventListTypeDecl, ExplicitInvokeDecl, FailTypeDecl, InvariantDecl, InvokeParameterDecl, ListTypeDecl, MapEntryTypeDecl, MapTypeDecl, MemberFieldDecl, MethodDecl, NamespaceConstDecl, NamespaceDeclaration, NamespaceFunctionDecl, OkTypeDecl, OptionTypeDecl, PostConditionDecl, PreConditionDecl, PrimitiveEntityTypeDecl, QueueTypeDecl, ResourceInformation, ResultTypeDecl, SetTypeDecl, SomeTypeDecl, StackTypeDecl, TaskActionDecl, TaskConfiguration, TaskDecl, TypedeclTypeDecl, TypeFunctionDecl, ValidateDecl, AbstractConceptTypeDecl } from "../../frontend/assembly.js";
import { computeInvokeKeyForAgentDecl, computeInvokeKeyForAPIDecl, computeInvokeKeyForLambdaFunction, computeInvokeKeyForNamespaceFunction, computeInvokeKeyForTaskAction, computeInvokeKeyForTypeFunction, computeInvokeKeyForTypeMethod, computeResolveKeyForInvoke, InvokeInstantiationInfo, LambdaInstantiationInfo, NamespaceInstantiationInfo, TypeInstantiationInfo, VCallOptEntry } from "./instantiations.js";
import { AutoTypeSignature, DashResultTypeSignature, EListTypeSignature, FormatPathTypeSignature, FormatStringTypeSignature, LambdaTypeSignature, NominalTypeSignature, TemplateNameMapper, TemplateTypeSignature, TypeSignature, VoidTypeSignature } from "../../frontend/type.js";
import { AbortStatement, AbstractBodyImplementation, AccessEnumExpression, AccessEnvValueExpression, AccessNamespaceConstantExpression, AccessStaticFieldExpression, AccessVariableExpression, AgentInvokeExpression, APIInvokeExpression, AbstractArgumentValue, BaseRValueExpression, BinAddExpression, BinDivExpression, BinKeyEqExpression, BinKeyNeqExpression, BinMultExpression, BinSubExpression, BlockStatement, BodyImplementation, BuiltinBodyImplementation, CallNamespaceFunctionExpression, CallRefInvokeExpression, CallRefSelfExpression, CallRefThisExpression, CallRefVariableExpression, CallTaskActionExpression, CallTypeFunctionExpression, ChkLogicBaseExpression, ChkLogicExpression, ChkLogicExpressionTag, ChkLogicImpliesExpression, ConditionalValueExpression, ConstructorEListExpression, ConstructorLambdaExpression, ConstructorPrimaryExpression, DebugStatement, DispatchPatternStatement, DispatchTaskStatement, EmptyStatement, Expression, ExpressionBodyImplementation, ExpressionTag, FormatStringArgComponent, FormatStringComponent, HoleBodyImplementation, HoleExpression, HoleStatement, IfElifElseStatement, IfElseStatement, IfStatement, ITestGuard, ITestGuardSet, KeyCompareEqExpression, KeyCompareLessExpression, LambdaInvokeExpression, LiteralFormatCStringExpression, LiteralFormatStringExpression, LiteralTypedCStringExpression, LiteralTypeDeclValueExpression, LiteralTypedFormatCStringExpression, LiteralTypedFormatStringExpression, LiteralTypedStringExpression, LogicAndExpression, LogicOrExpression, MapEntryConstructorExpression, MatchStatement, NumericEqExpression, NumericGreaterEqExpression, NumericGreaterExpression, NumericLessEqExpression, NumericLessExpression, NumericNeqExpression, ParseAsTypeExpression, PostfixAsConvert, PostfixAssignFields, PostfixInvoke, PostfixIsTest, PostfixSliceOperator, PostfixOp, PostfixOpTag, PrefixNegateOrPlusOpExpression, PrefixNotOpExpression, ReturnMultiStatement, ReturnSingleStatement, ReturnVoidStatement, RValueExpression, RValueExpressionTag, SelfUpdateStatement, SpecialConstructorExpression, StandardBodyImplementation, Statement, StatementTag, SwitchStatement, TaskAccessInfoExpression, TaskAllExpression, TaskCheckAndHandleTerminationStatement, TaskDashExpression, TaskMultiExpression, TaskRaceExpression, TaskRunExpression, TaskStatusStatement, TaskYieldStatement, ThisUpdateStatement, UpdateStatement, VariableAssignmentStatement, VariableDeclarationStatement, VariableInitializationStatement, VariableMultiAssignmentStatement, VariableMultiDeclarationStatement, VariableMultiInitializationStatement, VarUpdateStatement, VoidRefCallStatement, StdArgumentValue, InterpolateFormatExpression, PostfixAccessFromIndex, PostfixAccessFromName, PostfixProjectFromNames, ITest, ITestType, ITestTypeGuard, ITestBinderGuard, ShortCircuitAssignRHSExpression } from "../../frontend/body.js";
import { SourceInfo } from "../../frontend/build_decls.js";

class PendingNamespaceFunction {
    readonly namespace: NamespaceDeclaration;
    readonly function: NamespaceFunctionDecl;
    readonly instantiation: TypeSignature[];
    readonly lambdas: { pname: string, psigkey: string }[];

    readonly fkey: string;

    constructor(namespace: NamespaceDeclaration, func: NamespaceFunctionDecl, instantiation: TypeSignature[], lambdas: { pname: string, psigkey: string }[], fkey: string) {
        this.namespace = namespace;
        this.function = func;
        this.instantiation = instantiation;
        this.lambdas = lambdas;

        this.fkey = fkey;
    }
}

class PendingTypeFunction {
    readonly type: TypeSignature;
    readonly function: TypeFunctionDecl;
    readonly instantiation: TypeSignature[];
    readonly lambdas: { pname: string, psigkey: string }[];

    readonly fkey: string;

    constructor(type: TypeSignature, func: TypeFunctionDecl, instantiation: TypeSignature[], lambdas: { pname: string, psigkey: string }[], fkey: string) {
        this.type = type;
        this.function = func;
        this.instantiation = instantiation;
        this.lambdas = lambdas;

        this.fkey = fkey;;
    }
}

class PendingAgentOrAPIInvoke {
    readonly namespace: NamespaceDeclaration;
    readonly aainvkoke: AgentDecl | APIDecl;
    readonly instantiation: TypeSignature[];

    readonly fkey: string;

    constructor(namespace: NamespaceDeclaration, aainvoke: AgentDecl | APIDecl, instantiation: TypeSignature[], fkey: string) {
        this.namespace = namespace;
        this.aainvkoke = aainvoke;
        this.instantiation = instantiation;

        this.fkey = fkey;;
    }
}

class PendingTypeMethod {
    readonly type: TypeSignature;
    readonly method: MethodDecl;
    readonly instantiation: TypeSignature[];
    readonly lambdas: { pname: string, psigkey: string }[];

    readonly mkey: string;
    readonly prepostikey: string;

    constructor(type: TypeSignature, mthd: MethodDecl, instantiation: TypeSignature[], lambdas: { pname: string, psigkey: string }[], mkey: string, prepostikey: string) {
        this.type = type;
        this.method = mthd;
        this.instantiation = instantiation;
        this.lambdas = lambdas;

        this.mkey = mkey;
        this.prepostikey = prepostikey;
    }
}

class PendingTaskAction {
    readonly type: TypeSignature;
    readonly action: TaskActionDecl;

    readonly mkey: string;

    constructor(type: TypeSignature, action: TaskActionDecl, mkey: string) {
        this.type = type;
        this.action = action;

        this.mkey = mkey;
    }
}

class PendingNominalTypeDecl {
    readonly type: AbstractNominalTypeDecl;
    readonly instantiation: TypeSignature[];

    readonly tkey: string;
    readonly tsig: TypeSignature;

    constructor(tkeystr: string, tsig: TypeSignature, type: AbstractNominalTypeDecl, instantiation: TypeSignature[]) {
        this.type = type;
        this.tsig = tsig;
        this.instantiation = instantiation;

        this.tkey = tkeystr;
    }
}

class ScopeUseFrame {
    capturedVars: [string, TypeSignature, "outer" |  "local" | "param"][] = [];
    capturedLambdas: { pname: string, psigkey: string, rpos: "outer" | "local" | "param" }[] = [];
    capturedTemplateNames: string[] = [];

    constructor() {
    }
}

class Monomorphizer {
    readonly assembly: Assembly;
    readonly instantiation: NamespaceInstantiationInfo[];

    lambdaCtr: number = 0;
    lambdaScopes: ScopeUseFrame[] = [];
    lambdamap: Map<number, string> = new Map<number, string>();
    callinstmap: Map<number, [string, string]> = new Map<number, [string, string]>();

    readonly wellknowntypes: Map<string, TypeSignature>;

    readonly pendingNominalTypeDecls: PendingNominalTypeDecl[] = [];
    readonly pendingNamespaceFunctions: PendingNamespaceFunction[] = [];
    readonly pendingAgentsAndAPIs: PendingAgentOrAPIInvoke[] = [];
    readonly pendingTypeFunctions: PendingTypeFunction[] = [];
    readonly pendingTypeMethods: PendingTypeMethod[] = [];
    readonly pendingTaskActions: PendingTaskAction[] = [];

    readonly completedInstantiations: Set<string> = new Set<string>();
    readonly completedNamespaceFunctions: Set<string> = new Set<string>();
    readonly completedTypeFunctions: Set<string> = new Set<string>();
    readonly completedAgentsAndAPIs: Set<string> = new Set<string>();
    readonly completedMemberMethods: Set<string> = new Set<string>();
    readonly completedTaskActions: Set<string> = new Set<string>();

    readonly instantiatedVMethodCalls: { ikey: string, enclosingType: TypeSignature, mdecl: MethodDecl, terms: TypeSignature[], lambdas: { pname: string, psigkey: string }[] }[] = [];
    readonly instantiatedVTypeDefs: { tsig: TypeSignature, tmapping: TemplateNameMapper | undefined, tdecl: AbstractNominalTypeDecl, vsupers: TypeSignature[], terms: TypeSignature[] }[] = [];

    currentMapping: TemplateNameMapper | undefined = undefined;
    currentLambdaMapping: Map<string, string> | undefined = undefined;
    currentNSInstantiation: NamespaceInstantiationInfo | undefined = undefined;

    constructor(assembly: Assembly, wellknowntypes: Map<string, TypeSignature>) {
        this.assembly = assembly;
        this.instantiation = [];

        this.wellknowntypes = wellknowntypes;
    }

    private getWellKnownType(name: string): TypeSignature {
        assert(this.wellknowntypes.has(name), `Well known type ${name} not found`);
        return this.wellknowntypes.get(name) as TypeSignature;
    }

    private isAlreadySeenType(tkey: string): boolean {
        return this.completedInstantiations.has(tkey) || this.pendingNominalTypeDecls.some((pntd) => pntd.tkey === tkey);
    }

    private isAlreadySeenNamespaceFunction(fkey: string): boolean {
        return this.completedNamespaceFunctions.has(fkey) || this.pendingNamespaceFunctions.some((pnf) => pnf.fkey === fkey);
    }

    private isAlreadySeenTypeFunction(tkey: string): boolean {
        return this.completedTypeFunctions.has(tkey) || this.pendingTypeFunctions.some((ptf) => ptf.fkey === tkey);
    }

    private isAlreadySeenAgentsAndAPIs(akey: string): boolean {
        return this.completedAgentsAndAPIs.has(akey) || this.pendingAgentsAndAPIs.some((ptf) => ptf.fkey === akey);
    }

    private isAlreadySeenMemberMethod(mkey: string): boolean {
        return this.completedMemberMethods.has(mkey) || this.pendingTypeMethods.some((ptm) => ptm.mkey === mkey);
    }

    private isAlreadySeenTaskAction(mkey: string): boolean {
        return this.completedTaskActions.has(mkey) || this.pendingTaskActions.some((ptm) => ptm.mkey === mkey);
    }

    //Given a type signature -- instantiate it and all sub-component types
    private instantiateTypeSignature(type: TypeSignature, mapping: TemplateNameMapper | undefined) {
        if(type instanceof VoidTypeSignature) {
            return;
        }

        if(this.lambdaScopes.length > 0) {
            let tnames: Set<string> = new Set<string>();
            type.gatherTemplateBindings(tnames);

            const sscope = this.lambdaScopes[this.lambdaScopes.length - 1];
            tnames.forEach((tn) => {
                if(!sscope.capturedTemplateNames.includes(tn)) {
                    sscope.capturedTemplateNames.push(tn);
                }
            });
        }

        const rt = mapping !== undefined ? type.remapTemplateBindings(mapping) : type;
        if(this.isAlreadySeenType(rt.tkeystr)) {
            return;
        }

        else if(rt instanceof NominalTypeSignature) {
            rt.alltermargs.forEach((tt) => this.instantiateTypeSignature(tt, mapping));
            this.pendingNominalTypeDecls.push(new PendingNominalTypeDecl(rt.tkeystr, rt, rt.decl, rt.alltermargs));
        }
        else if(rt instanceof EListTypeSignature) {
            rt.entries.forEach((tt) => this.instantiateTypeSignature(tt, mapping));
            (this.currentNSInstantiation as NamespaceInstantiationInfo).elists.set(rt.tkeystr, rt);
        }
        else if(rt instanceof DashResultTypeSignature) {
            rt.entries.forEach((tt) => this.instantiateTypeSignature(tt, mapping));
        }
        else if(rt instanceof LambdaTypeSignature) {
            rt.params.forEach((param) => this.instantiateTypeSignature(param.type, mapping));
            this.instantiateTypeSignature(rt.resultType, mapping);
        }
        else if(rt instanceof FormatStringTypeSignature) {
            rt.terms.forEach((tt) => this.instantiateTypeSignature(tt.argtype, mapping));
            this.instantiateTypeSignature(rt.rtype, mapping);
        }
        else if(rt instanceof FormatPathTypeSignature) {
            rt.terms.forEach((tt) => this.instantiateTypeSignature(tt.argtype, mapping));
            this.instantiateTypeSignature(rt.rtype, mapping);
        }
        else {
            //Lambda parameter packs are only introduced in monomorphize to we should not get them here
            assert(false, "Unknown TypeSignature type -- " + rt.tkeystr);
        }
    }

    //Given a namespace function -- instantiate it
    private instantiateNamespaceFunction(ns: NamespaceDeclaration, fdecl: NamespaceFunctionDecl, terms: TypeSignature[], lambdas: { pname: string, psigkey: string }[]) {
        const fkey = computeInvokeKeyForNamespaceFunction(ns, fdecl, terms, lambdas);

        if(this.isAlreadySeenNamespaceFunction(fkey)) {
            return;
        }

        this.pendingNamespaceFunctions.push(new PendingNamespaceFunction(ns, fdecl, terms, lambdas, fkey));
    }

    //Given a type function -- instantiate it
    private instantiateTypeFunction(enclosingType: TypeSignature, fdecl: TypeFunctionDecl, terms: TypeSignature[], lambdas: { pname: string, psigkey: string }[]) {
        const fkey = computeInvokeKeyForTypeFunction(enclosingType, fdecl, terms, lambdas);

        if(this.isAlreadySeenTypeFunction(fkey)) {
            return;
        }

        this.pendingTypeFunctions.push(new PendingTypeFunction(enclosingType, fdecl, terms, lambdas, fkey));
    }

    //Given a agnet or api -- instantiate it
    private instantiateAgentOrAPI(ns: NamespaceDeclaration, adecl: AgentDecl | APIDecl, tterms: TypeSignature[]) {
        const akey = computeInvokeKeyForAgentDecl(ns, adecl, tterms);

        if(this.isAlreadySeenAgentsAndAPIs(akey)) {
            return;
        }

        this.pendingAgentsAndAPIs.push(new PendingAgentOrAPIInvoke(ns, adecl, tterms, akey));
    }

    //Given a type method -- instantiate it
    private instantiateSpecificResolvedMemberMethod(enclosingType: TypeSignature, mdecl: MethodDecl, terms: TypeSignature[], lambdas: { pname: string, psigkey: string }[], prepostikey: string) {
        const mkey = computeInvokeKeyForTypeMethod(enclosingType, mdecl, terms, lambdas);

        if(this.isAlreadySeenMemberMethod(mkey)) {
            return;
        }

        this.pendingTypeMethods.push(new PendingTypeMethod(enclosingType, mdecl, terms, lambdas, mkey, prepostikey));
    }

    //Given a virtual method decl -- track the instantiaiton
    private setInstantiatedVMethodCall(enclosingType: TypeSignature, mdecl: MethodDecl, terms: TypeSignature[], lambdas: { pname: string, psigkey: string }[]) {
        const mkey = computeInvokeKeyForTypeMethod(enclosingType, mdecl, terms, lambdas);

        if(this.instantiatedVMethodCalls.some(v => v.ikey === mkey)) {
            return;
        }

        this.instantiatedVMethodCalls.push({ ikey: mkey, enclosingType: enclosingType, mdecl: mdecl, terms: terms, lambdas: lambdas });
    }

    //Given a agnet or api -- instantiate it
    private instantiateTaskAction(tasktype: TypeSignature, adecl: TaskActionDecl) {
        const akey = computeInvokeKeyForTaskAction(tasktype, adecl);

        if(this.isAlreadySeenTaskAction(akey)) {
            return;
        }

        this.pendingTaskActions.push(new PendingTaskAction(tasktype, adecl, akey));
    }

    private instantiateStringFormatsList(formats: FormatStringComponent[]) {
        for(let i = 0; i < formats.length; ++i) {
            const fc = formats[i];
            if(fc instanceof FormatStringArgComponent && !(fc.argType instanceof AutoTypeSignature)) {
                this.instantiateTypeSignature(fc.argType, this.currentMapping);
            }
        }
    }

    private processITestAsBoolean(src: TypeSignature, tt: ITest) {
        this.instantiateTypeSignature(src, this.currentMapping);
        
        if(tt instanceof ITestType) {
            this.instantiateTypeSignature(tt.ttype, this.currentMapping);
        }
        else {
            ; //any needed instantiations will happen in the specific type processing (e.g. Option<T> will also force processing Some<T> and None)
        }
    }

    private processITestAsConvert(src: TypeSignature, tt: ITest) {
        this.instantiateTypeSignature(src, this.currentMapping);
        
        if(tt instanceof ITestType) {
            this.instantiateTypeSignature(tt.ttype, this.currentMapping);
        }
        else {
            ; //any needed instantiations will happen in the specific type processing (e.g. Option<T> will also force processing Some<T> and None)
        }
    }

    private instantiateITestGuardExpression(exp: Expression) {
        switch (exp.tag) {
            case ExpressionTag.CallRefVariableExpression: {
                this.instantiateCallRefVariableExpression(exp as CallRefVariableExpression);
            }
            case ExpressionTag.CallRefThisExpression: {
                this.instantiateCallRefThisExpression(exp as CallRefThisExpression);
            }
            case ExpressionTag.CallRefSelfExpression: {
                this.instantiateCallRefSelfExpression(exp as CallRefSelfExpression);
            }
            case ExpressionTag.CallTaskActionExpression: {
                this.instantiateCallTaskActionExpression(exp as CallTaskActionExpression);
            }
            default: {
                const ttag = exp.tag;

                if(ttag === ExpressionTag.CallNamespaceFunctionExpression) {
                    this.instantiateCallNamespaceFunctionExpression(exp as CallNamespaceFunctionExpression);
                }
                else if(ttag === ExpressionTag.CallTypeFunctionExpression) {
                    this.instantiateCallTypeFunctionExpression(exp as CallTypeFunctionExpression);
                }
                else if(ttag === ExpressionTag.LambdaInvokeExpression) {
                    this.instantiateLambdaInvokeExpression(exp as LambdaInvokeExpression);
                }
                else if(ttag === ExpressionTag.PostfixOpExpression) {
                    this.instantiatePostfixOp(exp as PostfixOp);
                }
                else if(ttag === ExpressionTag.PrefixNotOpExpression) {
                    this.instantiateITestGuardExpression((exp as PrefixNotOpExpression).exp);
                }
                else if(ttag === ExpressionTag.LogicAndExpression) {
                    (exp as LogicAndExpression).exps.forEach((e) => this.instantiateITestGuardExpression(e));
                }
                else {
                    this.instantiateExpression(exp);
                }
            }
        }
    }

    private instantiateITestGuard(tt: ITestGuard) {
        this.instantiateITestGuardExpression(tt.exp);

        if(tt instanceof ITestTypeGuard) {
            this.processITestAsBoolean(tt.exp.getType(), tt.itest);
        }
        if(tt instanceof ITestBinderGuard) {
            this.processITestAsConvert(tt.exp.getType(), tt.itest);
        }
    }

    private instantiateITestGuardSet(tt: ITestGuardSet) {
        tt.guards.forEach((guard) => this.instantiateITestGuard(guard));
    }

    private instantiateArgumentList(args: AbstractArgumentValue[], pnames: string[], shuffleinfo: [number, TypeSignature][]): { pname: string, psigkey: string }[] {
        let linfos: { pname: string, psigkey: string }[] = [];

        for(let i = 0; i < shuffleinfo.length; ++i) {
            const [idx, _] = shuffleinfo[i];
            const arg = args[idx];

            if(arg instanceof StdArgumentValue) { 
                if(!(arg.exp.getType() instanceof LambdaTypeSignature)) {
                    this.instantiateExpression(arg.exp);
                }
                else {
                    if(arg.exp instanceof AccessVariableExpression) {
                        const lkey = (this.currentLambdaMapping as Map<string, string>).get(arg.exp.srcname) as string;
                        linfos.push({pname: pnames[idx], psigkey: lkey});
                    }
                    if(arg.exp instanceof ConstructorLambdaExpression) {
                        const lkey = this.instantiateConstructorLambdaExpression((arg as StdArgumentValue).exp as ConstructorLambdaExpression);
                        linfos.push({pname: pnames[idx], psigkey: lkey});
                    }
                }
            }
        }

        return linfos;
    }

    private instantiateLiteralTypeDeclValueExpression(exp: LiteralTypeDeclValueExpression) {
        this.instantiateTypeSignature(exp.constype, this.currentMapping);
        this.instantiateExpression(exp.value);
    }

    private instantiateLiteralTypedStringExpression(exp: LiteralTypedStringExpression) {
        this.instantiateTypeSignature(exp.constype, this.currentMapping);
    }

    private instantiateLiteralTypedCStringExpression(exp: LiteralTypedCStringExpression) {
        this.instantiateTypeSignature(exp.constype, this.currentMapping);
    }

    private instantiateLiteralTypedFormatStringExpression(exp: LiteralTypedFormatStringExpression) {
        this.instantiateTypeSignature(exp.constype, this.currentMapping);
        this.instantiateStringFormatsList(exp.fmts);
    }

    private instantiateLiteralTypedFormatCStringExpression(exp: LiteralTypedFormatCStringExpression) {
        this.instantiateTypeSignature(exp.constype, this.currentMapping);
        this.instantiateStringFormatsList(exp.fmts);
    }
    
    private instantiateAccessEnvValueExpression(exp: AccessEnvValueExpression) {
        if(exp.optoftype !== undefined) {
            this.instantiateTypeSignature(exp.optoftype, this.currentMapping);
        }
    }

    private instantiateTaskAccessInfoExpression(exp: TaskAccessInfoExpression) {
        return;
    }

    private instantiateNamespaceConstExpression(exp: AccessNamespaceConstantExpression) {
        return;
    }

    private instantiateAccessStaticFieldExpression(exp: AccessStaticFieldExpression) {
        this.instantiateTypeSignature(exp.stype, this.currentMapping);
        this.instantiateTypeSignature(exp.resolvedDeclType as NominalTypeSignature, this.currentMapping);
    }

    private instantiateAccessEnumExpression(exp: AccessEnumExpression) {
        this.instantiateTypeSignature(exp.stype, this.currentMapping);
    }

    private instantiateAccessVariableExpression(exp: AccessVariableExpression) {
        if(exp.isCaptured) {
            if(!(exp.getType() instanceof LambdaTypeSignature)) {
                if(this.lambdaScopes[this.lambdaScopes.length - 1].capturedVars.find((ctn) => ctn[0] === exp.srcname) === undefined) {
                    this.lambdaScopes[this.lambdaScopes.length - 1].capturedVars.push([exp.srcname, exp.getType(), exp.ocapture as "outer" | "local" | "param"]);
                }
            }
            else {
                if(this.lambdaScopes[this.lambdaScopes.length - 1].capturedLambdas.find((ctl) => ctl.pname === exp.srcname) === undefined) {
                    const ll = (this.currentLambdaMapping as Map<string, string>).get(exp.srcname) as string;
                    this.lambdaScopes[this.lambdaScopes.length - 1].capturedLambdas.push({ pname: exp.srcname, psigkey: ll, rpos: exp.ocapture as "outer" | "local" | "param" });
                }
            }
        }
        return;
    }

    private instantiateCollectionConstructor(decl: AbstractCollectionTypeDecl, t: NominalTypeSignature, args: AbstractArgumentValue[]) {
        for(let i = 0; i < args.length; ++i) {
            const arg = args[i];
            if(arg instanceof StdArgumentValue) {
                this.instantiateExpression(arg.exp);
            }
        }

        if(decl instanceof ListTypeDecl) {
            ; //Nothing additional to do for List
        }
        else if(decl instanceof StackTypeDecl) {
            ; //Nothing additional to do for Stack
        }
        else if(decl instanceof QueueTypeDecl) {
            ; //Nothing additional to do for Queue
        }
        else if(decl instanceof SetTypeDecl) {
            ; //Nothing additional to do for Set
        }
        else {
            const medecl = this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "MapEntry") as MapTypeDecl;
            const metdecl = new NominalTypeSignature(t.sinfo, undefined, medecl, [t.alltermargs[0], t.alltermargs[1]]);
            this.instantiateTypeSignature(metdecl, this.currentMapping);
        }
    }

    private instantiateConstructorPrimaryExpression(exp: ConstructorPrimaryExpression) {
        this.instantiateTypeSignature(exp.ctype, this.currentMapping);

        if(exp.elemtype !== undefined) {
            this.instantiateTypeSignature(exp.elemtype, this.currentMapping);
        }

        for(let i = 0; i < exp.shuffleinfo.length; ++i) {
            if(exp.shuffleinfo[i][1] !== undefined) {
                this.instantiateTypeSignature(exp.shuffleinfo[i][1] as TypeSignature, this.currentMapping);
            }
            this.instantiateTypeSignature(exp.shuffleinfo[i][3], this.currentMapping);
        }

        const decl = exp.ctype.decl;
        if(decl instanceof AbstractCollectionTypeDecl) {
            this.instantiateCollectionConstructor(decl, exp.ctype, exp.args.args);
        }
        else {
            for(let i = 0; i < exp.args.args.length; ++i) {
                const sarg = exp.args.args[i];

                if(sarg instanceof StdArgumentValue) {
                    this.instantiateExpression(sarg.exp);
                }
            }
        }
    }
    
    private instantiateConstructorEListExpression(exp: ConstructorEListExpression) {
        for(let i = 0; i < exp.args.args.length; ++i) {
            const sarg = exp.args.args[i];

            if(sarg instanceof StdArgumentValue) {
                this.instantiateExpression(sarg.exp);
            }
        }
    }

    private instantiateConstructorLambdaExpression(exp: ConstructorLambdaExpression): string {
        this.lambdaScopes.push(new ScopeUseFrame());

        const olcons = this.lambdamap;
        const nlcons = new Map<number, string>();
        this.lambdamap = nlcons;

        const ominvmap = this.callinstmap;
        const nlinvmap = new Map<number, [string, string]>();
        this.callinstmap = nlinvmap;

        this.instantiateBodyImplementation(exp.invoke.body);

        this.lambdamap = olcons;
        this.callinstmap = ominvmap;

        const linfo = this.lambdaScopes.pop() as ScopeUseFrame;
        if(this.lambdaScopes.length !== 0) {
            const lcaptures = exp.lcaptures as { vname: string, vtype: TypeSignature, ocapture: "local" | "param" | "outer" }[];
            const pscope = this.lambdaScopes[this.lambdaScopes.length - 1];

            const nvcaptures = linfo.capturedVars.filter((cv) => lcaptures.some((lc) => lc.vname === cv[0] && lc.ocapture === "outer") && !pscope.capturedVars.some((ov) => ov[0] === cv[0]));
            pscope.capturedVars.push(...nvcaptures);
            
            const nlcaptures = linfo.capturedLambdas.filter((lv) => lcaptures.some((lc) => lc.vname === lv.pname && lc.ocapture === "outer") && !pscope.capturedLambdas.some((ov) => ov.pname === lv.pname));
            pscope.capturedLambdas.push(...nlcaptures);

            pscope.capturedTemplateNames.push(...linfo.capturedTemplateNames);
        }

        if(linfo.capturedTemplateNames.length === 0 && linfo.capturedLambdas.length === 0) {
            const psigkey = `fn_${exp.monomorphizedUID}`;

            const linst = new LambdaInstantiationInfo(psigkey, undefined, nlcons, nlinvmap, [...linfo.capturedVars], [], [], exp.getType() as LambdaTypeSignature, exp.invoke);

            this.lambdamap.set(exp.monomorphizedUID as number, psigkey);
            (this.currentNSInstantiation as NamespaceInstantiationInfo).lambdas.set(psigkey, linst);

            return psigkey;
        }
        else {
            const tbinds = linfo.capturedTemplateNames.map((ctn) => (this.currentMapping as TemplateNameMapper).resolveTemplateMapping(new TemplateTypeSignature(exp.sinfo, ctn)));
            const psigkey = computeInvokeKeyForLambdaFunction(`fn_${exp.monomorphizedUID}`, exp.sinfo.line, tbinds, linfo.capturedLambdas);

            let binds: TemplateNameMapper | undefined = undefined;
            if(tbinds.length !== 0) {
                let tmap = new Map<string, TypeSignature>();
                for(let i = 0; i < linfo.capturedTemplateNames.length; ++i) {
                    tmap.set(linfo.capturedTemplateNames[i], tbinds[i]);
                }

                binds = TemplateNameMapper.createInitialMapping(tmap);
            }

            const linst = new LambdaInstantiationInfo(psigkey, binds, nlcons, nlinvmap, [...linfo.capturedVars], linfo.capturedLambdas, linfo.capturedTemplateNames, exp.getType() as LambdaTypeSignature, exp.invoke);

            this.lambdamap.set(exp.monomorphizedUID as number, psigkey);
            (this.currentNSInstantiation as NamespaceInstantiationInfo).lambdas.set(psigkey, linst);

            return psigkey;
        }
    }

    private instantiateLambdaInvokeExpression(exp: LambdaInvokeExpression) {
        this.instantiateTypeSignature(exp.lambda as LambdaTypeSignature, this.currentMapping);

        this.instantiateArgumentList(exp.args.args, (exp.lambda as LambdaTypeSignature).params.map((p) => p.name || "_"), exp.arginfo.map((ai, ii) => [ii, ai]));

        for(let i = 0; i < exp.arginfo.length; ++i) {
            this.instantiateTypeSignature(exp.arginfo[i], this.currentMapping);
        }

        if(exp.restinfo !== undefined) {
            const rparamtype = (this.currentMapping !== undefined ? (exp.resttype as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resttype as TypeSignature)) as NominalTypeSignature;
            let rargs: AbstractArgumentValue[] = [];

            for(let i = 0; i < exp.restinfo.length; ++i) {
                this.instantiateTypeSignature(exp.restinfo[i][1], this.currentMapping);
                rargs.push(exp.args.args[exp.restinfo[i][0]]);
            }

            this.instantiateCollectionConstructor(rparamtype.decl as AbstractCollectionTypeDecl, rparamtype, rargs);
        }

        const psigkey = (this.currentLambdaMapping as Map<string, string>).get(exp.name) as string;
        this.callinstmap.set(exp.monoinvid as number, [psigkey, psigkey]);
        
        if(exp.isCapturedLambda) {    
            this.lambdaScopes[this.lambdaScopes.length - 1].capturedLambdas.push({ pname: exp.name, psigkey: psigkey, rpos: exp.ocapture as "outer" | "local" | "param" });
        }
    }

    private instantiateSpecialConstructorExpression(exp: SpecialConstructorExpression) {
        this.instantiateTypeSignature(exp.constype as TypeSignature, this.currentMapping);
        for(let i = 0; i < exp.args.length; ++i) {
            this.instantiateExpression(exp.args[i]);
        }
    }

    private instantiateCallNamespaceFunctionExpression(exp: CallNamespaceFunctionExpression) {
        for(let i = 0; i < exp.terms.length; ++i) {
            this.instantiateTypeSignature(exp.terms[i], this.currentMapping);
        }

        const nns = this.assembly.resolveNamespaceDecl(exp.ns.ns) as NamespaceDeclaration;

        const nfd = exp.resolvedFunction as NamespaceFunctionDecl;
        const lambdas = this.instantiateArgumentList(exp.args.args, nfd.params.map((p) => p.name || "_"), exp.shuffleinfo);

        for(let i = 0; i < exp.shuffleinfo.length; ++i) {
            this.instantiateTypeSignature(exp.shuffleinfo[i][1], this.currentMapping);
        }
        if(exp.restinfo !== undefined) {
            const rparamtype = (this.currentMapping !== undefined ? (exp.resttype as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resttype as TypeSignature)) as NominalTypeSignature;
            let rargs: AbstractArgumentValue[] = [];

            for(let i = 0; i < exp.restinfo.length; ++i) {
                this.instantiateTypeSignature(exp.restinfo[i][1], this.currentMapping);
                rargs.push(exp.args.args[exp.restinfo[i][0]]);
            }

            this.instantiateCollectionConstructor(rparamtype.decl as AbstractCollectionTypeDecl, rparamtype, rargs);
        }

        const tterms = this.currentMapping !== undefined ? exp.terms.map((t) => t.remapTemplateBindings(this.currentMapping as TemplateNameMapper)) : exp.terms;
        const ikey = computeInvokeKeyForNamespaceFunction(nns, nfd, tterms, lambdas);

        this.callinstmap.set(exp.monoinvid as number, [ikey, ikey]);
        this.instantiateNamespaceFunction(nns, nfd, tterms, lambdas);
    }

    private instantiateCallTypeFunctionExpression(exp: CallTypeFunctionExpression) {
        this.instantiateTypeSignature(exp.ttype, this.currentMapping);

        for(let i = 0; i < exp.terms.length; ++i) {
            this.instantiateTypeSignature(exp.terms[i], this.currentMapping);
        }

        for(let i = 0; i < exp.shuffleinfo.length; ++i) {
            this.instantiateTypeSignature(exp.shuffleinfo[i][1], this.currentMapping);
        }
        if(exp.restinfo !== undefined) {
            const rparamtype = (this.currentMapping !== undefined ? (exp.resttype as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resttype as TypeSignature)) as NominalTypeSignature;
            let rargs: AbstractArgumentValue[] = [];

            for(let i = 0; i < exp.restinfo.length; ++i) {
                this.instantiateTypeSignature(exp.restinfo[i][1], this.currentMapping);
                rargs.push(exp.args.args[exp.restinfo[i][0]]);
            }

            this.instantiateCollectionConstructor(rparamtype.decl as AbstractCollectionTypeDecl, rparamtype, rargs);
        }

        if(exp.isSpecialCall) {
            if(exp.name === "meld") {
                const enclosingType = this.currentMapping !== undefined ? (exp.ttype as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.ttype as TypeSignature);
                const fdecl = ((enclosingType as NominalTypeSignature).decl as AbstractNominalTypeDecl).functions.find((f) => f.name === "meld") as TypeFunctionDecl;

                this.instantiateExpression((exp.args.args[0] as StdArgumentValue).exp);
                this.instantiateExpression((exp.args.args[1] as StdArgumentValue).exp);

                const ikey = computeInvokeKeyForTypeFunction(enclosingType, fdecl, [], []);

                this.callinstmap.set(exp.monoinvid as number, [ikey, ikey]);
                this.instantiateTypeFunction(enclosingType, fdecl, [], []);
            }
        }
        else {
            this.instantiateTypeSignature(exp.resolvedDeclType as TypeSignature, this.currentMapping);
            
            const fdecl = exp.resolvedFunction as TypeFunctionDecl;
            const lambdas = this.instantiateArgumentList(exp.args.args, fdecl.params.map((p) => p.name || "_"), exp.shuffleinfo);

            const enclosingType = this.currentMapping !== undefined ? (exp.resolvedDeclType as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resolvedDeclType as TypeSignature);
            const tterms = this.currentMapping !== undefined ? exp.terms.map((t) => t.remapTemplateBindings(this.currentMapping as TemplateNameMapper)) : exp.terms;
            const ikey = computeInvokeKeyForTypeFunction(enclosingType, fdecl, tterms, lambdas);

            this.callinstmap.set(exp.monoinvid as number, [ikey, ikey]);
            this.instantiateTypeFunction(enclosingType, fdecl, tterms, lambdas);
        }
    }

    private instantiateParseAsTypeExpression(exp: ParseAsTypeExpression) {
        this.instantiateTypeSignature(exp.ttype, this.currentMapping);
        this.instantiateExpression(exp.exp);
    }

    private instantiateInterpolateFormatExpression(exp: InterpolateFormatExpression) {
        if(exp.decloftype !== undefined) {
            this.instantiateTypeSignature(exp.decloftype, this.currentMapping);
        }

        this.instantiateExpression(exp.fmtString);
        for(let i = 0; i < exp.args.length; ++i) {
            this.instantiateExpression(exp.args[i].exp);
        }
    
        if(exp.actualoftype !== undefined) {
            this.instantiateTypeSignature(exp.actualoftype, this.currentMapping);
        }
    }

    private instantiatePostfixAccessFromName(exp: PostfixAccessFromName) {
        this.instantiateTypeSignature(exp.declaredInType as TypeSignature, this.currentMapping);
    }

    private instantiatePostfixProjectFromNames(exp: PostfixProjectFromNames) {
        assert(false, "Not Implemented -- instantiatePostfixProjectFromNames");
    }

    private instantiatePostfixAccessFromIndex(exp: PostfixAccessFromIndex) {
        //no need to do anything extra here
    }

    private instantiatePostfixIsTest(exp: PostfixIsTest) {
        this.processITestAsBoolean(exp.getRcvrType(), exp.ttest);
    }

    private instantiatePostfixAsConvert(exp: PostfixAsConvert) {
        this.processITestAsConvert(exp.getRcvrType(), exp.ttest);
    }

    private instantiatePostfixAssignFields(exp: PostfixAssignFields) {    
        for(let i = 0; i < exp.updates.length; ++i) {
            this.instantiateExpression(exp.updates[i][1]);
        }

        this.instantiateTypeSignature(exp.updatetype as TypeSignature, this.currentMapping);

        for(let i = 0; i < exp.updateinfo.length; ++i) {
            this.instantiateTypeSignature(exp.updateinfo[i].fieldtype, this.currentMapping);
            this.instantiateTypeSignature(exp.updateinfo[i].etype, this.currentMapping);
        }
    }

    private instantiatePostfixSliceOperator(exp: PostfixSliceOperator) {
        assert(false, "Not Implemented -- instantiatePostfixSliceOperator");
    }

    private instantiatePostfixInvoke(exp: PostfixInvoke) {
        if(exp.specificResolve !== undefined) {
            this.instantiateTypeSignature(exp.specificResolve, this.currentMapping);
        }

        this.instantiateTypeSignature(exp.resolvedDeclType as TypeSignature, this.currentMapping);
        if(exp.resolvedImplType !== undefined) {
            this.instantiateTypeSignature(exp.resolvedImplType as TypeSignature, this.currentMapping);
        }

        const mdd = exp.resolvedMethodDecl as MethodDecl;
        const lambdas = this.instantiateArgumentList(exp.args.args, mdd.params.map((p) => p.name || "_"), exp.shuffleinfo);

        for(let i = 0; i < exp.terms.length; ++i) {
            this.instantiateTypeSignature(exp.terms[i], this.currentMapping);
        }

        for(let i = 0; i < exp.shuffleinfo.length; ++i) {
            this.instantiateTypeSignature(exp.shuffleinfo[i][1], this.currentMapping);
        }
        if(exp.restinfo !== undefined) {
            const rparamtype = (this.currentMapping !== undefined ? (exp.resttype as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resttype as TypeSignature)) as NominalTypeSignature;
            let rargs: AbstractArgumentValue[] = [];

            for(let i = 0; i < exp.restinfo.length; ++i) {
                this.instantiateTypeSignature(exp.restinfo[i][1], this.currentMapping);
                rargs.push(exp.args.args[exp.restinfo[i][0]]);
            }

            this.instantiateCollectionConstructor(rparamtype.decl as AbstractCollectionTypeDecl, rparamtype, rargs);
        }

        const mdecl = this.currentMapping !== undefined ? (exp.resolvedDeclType as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resolvedDeclType as TypeSignature);
        const tterms = this.currentMapping !== undefined ? exp.terms.map((t) => t.remapTemplateBindings(this.currentMapping as TemplateNameMapper)) : exp.terms;
        const declikey = computeInvokeKeyForTypeMethod(mdecl, exp.resolvedMethodDecl as MethodDecl, tterms, lambdas);

        this.instantiateSpecificResolvedMemberMethod(mdecl, exp.resolvedMethodDecl as MethodDecl, tterms, lambdas, declikey);

        if(exp.resolvedMethodImpl === undefined) {
            const vcallinvkey = computeInvokeKeyForTypeMethod(mdecl, exp.resolvedMethodDecl as MethodDecl, tterms, lambdas) + "::_vcall_";
            this.callinstmap.set(exp.monoinvid as number, [vcallinvkey, declikey]);

            this.setInstantiatedVMethodCall(mdecl, exp.resolvedMethodDecl as MethodDecl, tterms, lambdas);
        }
        else {
            const mdef = this.currentMapping !== undefined ? (exp.resolvedImplType as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resolvedImplType as TypeSignature);
            const implikey = computeInvokeKeyForTypeMethod(mdef, exp.resolvedMethodImpl as MethodDecl, tterms, lambdas);

            this.callinstmap.set(exp.monoinvid as number, [implikey, declikey]);
            this.instantiateSpecificResolvedMemberMethod(mdef, exp.resolvedMethodImpl as MethodDecl, tterms, lambdas, implikey);
        }
    }

    private instantiatePostfixOp(exp: PostfixOp) {
        this.instantiateExpression(exp.rootExp);
        
        for(let i = 0; i < exp.ops.length; ++i) {
            const op = exp.ops[i];

            this.instantiateTypeSignature(op.getType(), this.currentMapping);
            this.instantiateTypeSignature(op.getRcvrType(), this.currentMapping);

            switch(op.tag) {
                case PostfixOpTag.PostfixAccessFromName: {
                    this.instantiatePostfixAccessFromName(op as PostfixAccessFromName);
                    break;
                }
                case PostfixOpTag.PostfixProjectFromNames: {
                    this.instantiatePostfixProjectFromNames(op as PostfixProjectFromNames);
                    break;
                }
                case PostfixOpTag.PostfixAccessFromIndex: {
                    this.instantiatePostfixAccessFromIndex(op as PostfixAccessFromIndex);
                    break;
                }
                case PostfixOpTag.PostfixIsTest: {
                    this.instantiatePostfixIsTest(op as PostfixIsTest);
                    break;
                }
                case PostfixOpTag.PostfixAsConvert: {
                    this.instantiatePostfixAsConvert(op as PostfixAsConvert);
                    break;
                }
                case PostfixOpTag.PostfixAssignFields: {
                    this.instantiatePostfixAssignFields(op as PostfixAssignFields);
                    break;
                }
                case PostfixOpTag.PostfixSliceOperator: {
                    this.instantiatePostfixSliceOperator(op as PostfixSliceOperator);
                    break;
                }
                case PostfixOpTag.PostfixInvoke: {
                    this.instantiatePostfixInvoke(op as PostfixInvoke);
                    break;
                }
                default: {
                    assert(false, "Unknown PostfixOpTag -- " + op.tag);
                }
            }
        }
    }

    private instantiatePrefixNotOpExpression(exp: PrefixNotOpExpression) {
        this.instantiateExpression(exp.exp);
    }

    private instantiatePrefixNegateOrPlusOpExpression(exp: PrefixNegateOrPlusOpExpression) {
        this.instantiateExpression(exp.exp);
    }

    private instantiateBinaryNumericArgs(lhs: Expression, rhs: Expression) {
        this.instantiateExpression(lhs);
        this.instantiateExpression(rhs);
    }

    private instantiateBinAddExpression(exp: BinAddExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateBinSubExpression(exp: BinSubExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateBinMultExpression(exp: BinMultExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateBinDivExpression(exp: BinDivExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateBinKeyEqExpression(exp: BinKeyEqExpression) {
        this.instantiateExpression(exp.lhs);
        this.instantiateExpression(exp.rhs);
    }

    private instantiateBinKeyNeqExpression(exp: BinKeyNeqExpression) {
        this.instantiateExpression(exp.lhs);
        this.instantiateExpression(exp.rhs);
    }

    private instantiateKeyCompareEqExpression(exp: KeyCompareEqExpression) {
        this.instantiateTypeSignature(exp.ktype, this.currentMapping);

        this.instantiateExpression(exp.lhs);
        this.instantiateExpression(exp.rhs);
    }

    private instantiateKeyCompareLessExpression(exp: KeyCompareLessExpression) {
        this.instantiateTypeSignature(exp.ktype, this.currentMapping);

        this.instantiateExpression(exp.lhs);
        this.instantiateExpression(exp.rhs);
    }

    private instantiateNumericEqExpression(exp: NumericEqExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateNumericNeqExpression(exp: NumericNeqExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateNumericLessExpression(exp: NumericLessExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateNumericLessEqExpression(exp: NumericLessEqExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateNumericGreaterExpression(exp: NumericGreaterExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateNumericGreaterEqExpression(exp: NumericGreaterEqExpression) {
        this.instantiateBinaryNumericArgs(exp.lhs, exp.rhs);
    }

    private instantiateLogicAndExpression(exp: LogicAndExpression) {
        exp.exps.forEach((e) => this.instantiateExpression(e));
    }

    private instantiateLogicOrExpression(exp: LogicOrExpression) {
        exp.exps.forEach((e) => this.instantiateExpression(e));
    }

    private instantiateHoleExpression(exp: HoleExpression) {
        if(exp.explicittype !== undefined) {
            this.instantiateTypeSignature(exp.explicittype, this.currentMapping);
        }

        if(exp.samplesfile !== undefined) {
            this.instantiateExpression(exp.samplesfile);
        }
    }

    private instantiateMapEntryConstructorExpression(exp: MapEntryConstructorExpression) {
        this.instantiateExpression(exp.kexp);
        this.instantiateExpression(exp.vexp);
    }

    private instantiateCallRefInvokeExpression(exp: CallRefInvokeExpression) {
        this.instantiateExpression(exp.rcvr);

        if(exp.specificResolve !== undefined) {
            this.instantiateTypeSignature(exp.specificResolve, this.currentMapping);
        }

        this.instantiateTypeSignature(exp.resolvedDeclType as TypeSignature, this.currentMapping);

        assert(exp.resolvedMethodImpl !== undefined, "Virtual calls on ref methods are not supported");
        this.instantiateTypeSignature(exp.resolvedImplType as TypeSignature, this.currentMapping);

        const mdd = exp.resolvedMethodDecl as MethodDecl;
        const lambdas = this.instantiateArgumentList(exp.args.args, mdd.params.map((p) => p.name || "_"), exp.shuffleinfo);

        for(let i = 0; i < exp.terms.length; ++i) {
            this.instantiateTypeSignature(exp.terms[i], this.currentMapping);
        }

        for(let i = 0; i < exp.shuffleinfo.length; ++i) {
            this.instantiateTypeSignature(exp.shuffleinfo[i][1], this.currentMapping);
        }
        if(exp.restinfo !== undefined) {
            const rparamtype = (this.currentMapping !== undefined ? (exp.resttype as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resttype as TypeSignature)) as NominalTypeSignature;
            let rargs: AbstractArgumentValue[] = [];

            for(let i = 0; i < exp.restinfo.length; ++i) {
                this.instantiateTypeSignature(exp.restinfo[i][1], this.currentMapping);
                rargs.push(exp.args.args[exp.restinfo[i][0]]);
            }

            this.instantiateCollectionConstructor(rparamtype.decl as AbstractCollectionTypeDecl, rparamtype, rargs);
        }

        const mdecl = this.currentMapping !== undefined ? (exp.resolvedImplType as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resolvedDeclType as TypeSignature);
        const tterms = this.currentMapping !== undefined ? exp.terms.map((t) => t.remapTemplateBindings(this.currentMapping as TemplateNameMapper)) : exp.terms;
        const ikey = computeInvokeKeyForTypeMethod(mdecl, mdd, tterms, lambdas);

        this.callinstmap.set(exp.monoinvid as number, [ikey, ikey]);
        this.instantiateSpecificResolvedMemberMethod(mdecl, mdd, tterms, lambdas, ikey);
    }

    private instantiateCallRefVariableExpression(exp: CallRefVariableExpression) {
        this.instantiateCallRefInvokeExpression(exp);
    }

    private instantiateCallRefThisExpression(exp: CallRefThisExpression) {
        this.instantiateCallRefInvokeExpression(exp);
    }

    private instantiateCallRefSelfExpression(exp: CallRefSelfExpression) {
        this.instantiateCallRefInvokeExpression(exp);
    }

    private instantiateCallTaskActionExpression(exp: CallTaskActionExpression) {
        
        this.instantiateTypeSignature(exp.resolvedTaskDecl as TypeSignature, this.currentMapping);
        
        for(let i = 0; i < exp.terms.length; ++i) {
            this.instantiateTypeSignature(exp.terms[i], this.currentMapping);
        }
        const mdd = exp.resolvedActionDecl as TaskActionDecl;
        
        for(let i = 0; i < exp.shuffleinfo.length; ++i) {
            this.instantiateTypeSignature(exp.shuffleinfo[i][1], this.currentMapping);
        }
        if(exp.restinfo !== undefined) {
            const rparamtype = (this.currentMapping !== undefined ? (exp.resttype as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resttype as TypeSignature)) as NominalTypeSignature;
            let rargs: AbstractArgumentValue[] = [];

            for(let i = 0; i < exp.restinfo.length; ++i) {
                this.instantiateTypeSignature(exp.restinfo[i][1], this.currentMapping);
                rargs.push(exp.args.args[exp.restinfo[i][0]]);
            }

            this.instantiateCollectionConstructor(rparamtype.decl as AbstractCollectionTypeDecl, rparamtype, rargs);
        }

        const mdecl = this.currentMapping !== undefined ? (exp.resolvedTaskDecl as TypeSignature).remapTemplateBindings(this.currentMapping) : (exp.resolvedTaskDecl as TypeSignature);
        const ikey = computeInvokeKeyForTaskAction(mdecl, mdd);

        this.callinstmap.set(exp.monoinvid as number, [ikey, ikey]);
        this.instantiateTaskAction(mdecl, mdd);
    }

    private instantiateTaskRunExpression(exp: TaskRunExpression) {
        assert(false, "Not Implemented -- instantiateTaskRunExpression");
    }

    private instantiateTaskMultiExpression(exp: TaskMultiExpression) {
        assert(false, "Not Implemented -- instantiateTaskMultiExpression");
    }

    private instantiateTaskDashExpression(exp: TaskDashExpression) {
        assert(false, "Not Implemented -- instantiateTaskDashExpression");
    }

    private instantiateTaskAllExpression(exp: TaskAllExpression) {
        assert(false, "Not Implemented -- instantiateTaskAllExpression");
    }

    private instantiateTaskRaceExpression(exp: TaskRaceExpression) {
        assert(false, "Not Implemented -- instantiateTaskRaceExpression");
    }

    private instantiateAPIInvokeExpression(exp: APIInvokeExpression) {
        const nns = this.assembly.resolveNamespaceDecl(exp.ns.ns) as NamespaceDeclaration;
        const agent = exp.resolvedAPI as APIDecl;

        for(let i = 0; i < exp.terms.length; ++i) {
            this.instantiateTypeSignature(exp.terms[i], this.currentMapping);
        }

        for(let i = 0; i < exp.args.length; ++i) {
            this.instantiateExpression(exp.args[i]);
        }

        const tterms = this.currentMapping !== undefined ? exp.terms.map((t) => t.remapTemplateBindings(this.currentMapping as TemplateNameMapper)) : exp.terms;
        const ikey = computeInvokeKeyForAgentDecl(nns, agent, tterms);

        this.callinstmap.set(exp.monoinvid as number, [ikey, ikey]);
        this.instantiateAgentOrAPI(nns, agent, tterms);
    }
    
    private instantiateAgentInvokeExpression(exp: AgentInvokeExpression) {
        const nns = this.assembly.resolveNamespaceDecl(exp.ns.ns) as NamespaceDeclaration;
        const agent = exp.resolvedAgent as AgentDecl;

        for(let i = 0; i < exp.terms.length; ++i) {
            this.instantiateTypeSignature(exp.terms[i], this.currentMapping);
        }

        for(let i = 0; i < exp.args.length; ++i) {
            this.instantiateExpression(exp.args[i]);
        }

        const tterms = this.currentMapping !== undefined ? exp.terms.map((t) => t.remapTemplateBindings(this.currentMapping as TemplateNameMapper)) : exp.terms;
        const ikey = computeInvokeKeyForAgentDecl(nns, agent, tterms);

        this.callinstmap.set(exp.monoinvid as number, [ikey, ikey]);
        this.instantiateAgentOrAPI(nns, agent, tterms);
    }

    private instantiateChkLogicExpression(exp: ChkLogicExpression) {
        if(exp.tag === ChkLogicExpressionTag.ChkLogicBaseExpression) {
            return this.instantiateExpression((exp as ChkLogicBaseExpression).exp);
        }
        else {
            const iiexp = exp as ChkLogicImpliesExpression;
            this.instantiateITestGuardSet(iiexp.lhs);

            for(let i = 0; i < iiexp.bbinds.length; ++i) {
            const bb = iiexp.bbinds[i];
            if(bb.ttrue !== undefined) {
                this.instantiateTypeSignature(bb.ttrue, this.currentMapping);
            }
            if(bb.tfalse !== undefined) {
                this.instantiateTypeSignature(bb.tfalse, this.currentMapping);
            }
        }

            this.instantiateExpression(iiexp.rhs);
        }
    }

    private instantiateConditionalValueExpression(exp: ConditionalValueExpression) {
        this.instantiateITestGuardSet(exp.guardset);

        for(let i = 0; i < exp.bbinds.length; ++i) {
            const bb = exp.bbinds[i];
            if(bb.ttrue !== undefined) {
                this.instantiateTypeSignature(bb.ttrue, this.currentMapping);
            }
            if(bb.tfalse !== undefined) {
                this.instantiateTypeSignature(bb.tfalse, this.currentMapping);
            }
        }

        this.instantiateBaseRValueExpression(exp.trueValue);
        this.instantiateBaseRValueExpression(exp.falseValue);
    }

    private instantiateShortCircuitAssignRHSExpression(exp: ShortCircuitAssignRHSExpression) {
        this.instantiateITestGuardExpression(exp.exp);

        this.processITestAsConvert(exp.exp.getType(), exp.itest);

        for(let i = 0; i < exp.bbinds.length; ++i) {
            const bb = exp.bbinds[i];
            if(bb.ttrue !== undefined) {
                this.instantiateTypeSignature(bb.ttrue, this.currentMapping);
            }
            if(bb.tfalse !== undefined) {
                this.instantiateTypeSignature(bb.tfalse, this.currentMapping);
            }
        }

        this.instantiateBaseRValueExpression(exp.exp);
        if(exp.failexp !== undefined) {
            this.instantiateBaseRValueExpression(exp.failexp);
        }
    }

    private instantiateBaseRValueExpression(exp: Expression) {
        const ttag = exp.tag;
        switch (ttag) {
            case ExpressionTag.CallRefVariableExpression: {
                this.instantiateCallRefVariableExpression(exp as CallRefVariableExpression);
                break;
            }
            case ExpressionTag.CallRefThisExpression: {
                this.instantiateCallRefThisExpression(exp as CallRefThisExpression);
                break;
            }
            case ExpressionTag.CallRefSelfExpression: {
                this.instantiateCallRefSelfExpression(exp as CallRefSelfExpression);
                break;
            }
            case ExpressionTag.CallTaskActionExpression: {
                this.instantiateCallTaskActionExpression(exp as CallTaskActionExpression);
                break;
            }
            case ExpressionTag.TaskRunExpression: {
                this.instantiateTaskRunExpression(exp as TaskRunExpression);
                break;
            }
            case ExpressionTag.TaskMultiExpression: {
                this.instantiateTaskMultiExpression(exp as TaskMultiExpression);
                break;
            }
            case ExpressionTag.TaskDashExpression: {
                this.instantiateTaskDashExpression(exp as TaskDashExpression);
                break;
            }
            case ExpressionTag.TaskAllExpression: {
                this.instantiateTaskAllExpression(exp as TaskAllExpression);
                break;
            }
            case ExpressionTag.TaskRaceExpression: {
                this.instantiateTaskRaceExpression(exp as TaskRaceExpression);
                break;
            }
            case ExpressionTag.APIInvokeExpression: {
                this.instantiateAPIInvokeExpression(exp as APIInvokeExpression);
                break;
            }
            case ExpressionTag.AgentInvokeExpression: {
                this.instantiateAgentInvokeExpression(exp as AgentInvokeExpression);
                break;
            }
            default: {
                this.instantiateExpression(exp);
                break;
            }
        }
    }

    // Add our rope instantiation here, check if we are cstring or string and go lookup ns to find the constructor for the correct size
    private instantiateExpression(exp: Expression) {
        this.instantiateTypeSignature(exp.getType(), this.currentMapping);

        switch (exp.tag) {
            case ExpressionTag.LiteralNoneExpression:
            case ExpressionTag.LiteralBoolExpression:
            case ExpressionTag.LiteralNatExpression:
            case ExpressionTag.LiteralIntExpression:
            case ExpressionTag.LiteralChkNatExpression:
            case ExpressionTag.LiteralChkIntExpression:
            case ExpressionTag.LiteralRationalExpression:
            case ExpressionTag.LiteralFloatExpression:
            case ExpressionTag.LiteralDecimalExpression:
            case ExpressionTag.LiteralDecimalDegreeExpression:
            case ExpressionTag.LiteralLatLongCoordinateExpression:
            case ExpressionTag.LiteralComplexNumberExpression:
            case ExpressionTag.LiteralByteBufferExpression:
            case ExpressionTag.LiteralUUIDv4Expression:
            case ExpressionTag.LiteralUUIDv7Expression:
            case ExpressionTag.LiteralSHAContentHashExpression:
            case ExpressionTag.LiteralTZDateTimeExpression:
            case ExpressionTag.LiteralTAITimeExpression:
            case ExpressionTag.LiteralPlainDateExpression:
            case ExpressionTag.LiteralPlainTimeExpression:
            case ExpressionTag.LiteralLogicalTimeExpression:
            case ExpressionTag.LiteralISOTimeStampExpression:
            case ExpressionTag.LiteralDeltaDateTimeExpression:
            case ExpressionTag.LiteralDeltaISOTimeStampExpression:
            case ExpressionTag.LiteralDeltaSecondsExpression:
            case ExpressionTag.LiteralDeltaLogicalExpression:
            case ExpressionTag.LiteralUnicodeRegexExpression:
            case ExpressionTag.LiteralCRegexExpression:
            case ExpressionTag.LiteralByteExpression:
            case ExpressionTag.LiteralCCharExpression:
            case ExpressionTag.LiteralUnicodeCharExpression:
            case ExpressionTag.LiteralStringExpression:
            case ExpressionTag.LiteralCStringExpression: {
                break; //nothing to do
            }
            case ExpressionTag.LiteralFormatStringExpression: {
                this.instantiateStringFormatsList((exp as LiteralFormatStringExpression).fmts);
                break;
            }
            case ExpressionTag.LiteralFormatCStringExpression: {
                this.instantiateStringFormatsList((exp as LiteralFormatCStringExpression).fmts);
                break;
            }
            case ExpressionTag.LiteralPathExpression:
            case ExpressionTag.LiteralPathFragmentExpression:
            case ExpressionTag.LiteralGlobExpression: {
                break; //nothing to do
            }
            case ExpressionTag.LiteralTypeDeclValueExpression: {
                this.instantiateLiteralTypeDeclValueExpression(exp as LiteralTypeDeclValueExpression);
                break;
            }
            case ExpressionTag.LiteralTypedStringExpression: {
                this.instantiateLiteralTypedStringExpression(exp as LiteralTypedStringExpression);
                break;
            }
            case ExpressionTag.LiteralTypedCStringExpression: {
                this.instantiateLiteralTypedCStringExpression(exp as LiteralTypedCStringExpression);
                break;
            }
            case ExpressionTag.LiteralTypedFormatStringExpression: {
                this.instantiateLiteralTypedFormatStringExpression(exp as LiteralTypedFormatStringExpression);
                break;
            }
            case ExpressionTag.LiteralTypedFormatCStringExpression: {
                this.instantiateLiteralTypedFormatCStringExpression(exp as LiteralTypedFormatCStringExpression);
                break;
            }
            case ExpressionTag.AccessEnvValueExpression: {
                this.instantiateAccessEnvValueExpression(exp as AccessEnvValueExpression);
                break;
            }
            case ExpressionTag.TaskAccessIDExpression: {
                this.instantiateTaskAccessInfoExpression(exp as TaskAccessInfoExpression);
                break;
            }
            case ExpressionTag.AccessNamespaceConstantExpression: {
                this.instantiateNamespaceConstExpression(exp as AccessNamespaceConstantExpression);
                break;
            }
            case ExpressionTag.AccessEnumExpression: {
                this.instantiateAccessEnumExpression(exp as AccessEnumExpression);
                break;
            }
            case ExpressionTag.AccessStaticFieldExpression: {
                this.instantiateAccessStaticFieldExpression(exp as AccessStaticFieldExpression);
                break;
            }
            case ExpressionTag.AccessVariableExpression: {
                this.instantiateAccessVariableExpression(exp as AccessVariableExpression);
                break;
            }
            case ExpressionTag.ConstructorPrimaryExpression: {
                this.instantiateConstructorPrimaryExpression(exp as ConstructorPrimaryExpression);
                break;
            }
            case ExpressionTag.ConstructorEListExpression: {
                this.instantiateConstructorEListExpression(exp as ConstructorEListExpression);
                break;
            }
            case ExpressionTag.ConstructorLambdaExpression: {
                this.instantiateConstructorLambdaExpression(exp as ConstructorLambdaExpression);
                break;
            }
            case ExpressionTag.LambdaInvokeExpression: {
                this.instantiateLambdaInvokeExpression(exp as LambdaInvokeExpression);
                break;
            }
            case ExpressionTag.SpecialConstructorExpression: {
                this.instantiateSpecialConstructorExpression(exp as SpecialConstructorExpression);
                break;
            }
            case ExpressionTag.CallNamespaceFunctionExpression: {
                this.instantiateCallNamespaceFunctionExpression(exp as CallNamespaceFunctionExpression);
                break;
            }
            case ExpressionTag.CallTypeFunctionExpression: {
                this.instantiateCallTypeFunctionExpression(exp as CallTypeFunctionExpression);
                break;
            }
            case ExpressionTag.ParseAsTypeExpression: {
                this.instantiateParseAsTypeExpression(exp as ParseAsTypeExpression);
                break;
            }
            case ExpressionTag.InterpolateFormatExpression: {
                this.instantiateInterpolateFormatExpression(exp as InterpolateFormatExpression);
                break;
            }
            case ExpressionTag.PostfixOpExpression: {
                this.instantiatePostfixOp(exp as PostfixOp);
                break;
            }
            case ExpressionTag.PrefixNotOpExpression: {
                this.instantiatePrefixNotOpExpression(exp as PrefixNotOpExpression);
                break;
            }
            case ExpressionTag.PrefixNegateOrPlusOpExpression: {
                this.instantiatePrefixNegateOrPlusOpExpression(exp as PrefixNegateOrPlusOpExpression);
                break;
            }
            case ExpressionTag.BinAddExpression: {
                this.instantiateBinAddExpression(exp as BinAddExpression);
                break;
            }
            case ExpressionTag.BinSubExpression: {
                this.instantiateBinSubExpression(exp as BinSubExpression);
                break;
            }
            case ExpressionTag.BinMultExpression: {
                this.instantiateBinMultExpression(exp as BinMultExpression);
                break;
            }
            case ExpressionTag.BinDivExpression: {
                this.instantiateBinDivExpression(exp as BinDivExpression);
                break;
            }
            case ExpressionTag.BinKeyEqExpression: {
                this.instantiateBinKeyEqExpression(exp as BinKeyEqExpression);
                break;
            }
            case ExpressionTag.BinKeyNeqExpression: {
                this.instantiateBinKeyNeqExpression(exp as BinKeyNeqExpression);
                break;
            }
            case ExpressionTag.KeyCompareEqExpression: {
                this.instantiateKeyCompareEqExpression(exp as KeyCompareEqExpression);
                break;
            }
            case ExpressionTag.KeyCompareLessExpression: {
                this.instantiateKeyCompareLessExpression(exp as KeyCompareLessExpression);
                break;
            }
            case ExpressionTag.NumericEqExpression: {
                this.instantiateNumericEqExpression(exp as NumericEqExpression);
                break;
            }
            case ExpressionTag.NumericNeqExpression: {
                this.instantiateNumericNeqExpression(exp as NumericNeqExpression);
                break;
            }
            case ExpressionTag.NumericLessExpression: {
                this.instantiateNumericLessExpression(exp as NumericLessExpression);
                break;
            }
            case ExpressionTag.NumericLessEqExpression: {
                this.instantiateNumericLessEqExpression(exp as NumericLessEqExpression);
                break;
            }
            case ExpressionTag.NumericGreaterExpression: {
                this.instantiateNumericGreaterExpression(exp as NumericGreaterExpression);
                break;
            }
            case ExpressionTag.NumericGreaterEqExpression: {
                this.instantiateNumericGreaterEqExpression(exp as NumericGreaterEqExpression);
                break;
            }
            case ExpressionTag.LogicAndExpression: {
                this.instantiateLogicAndExpression(exp as LogicAndExpression);
                break;
            }
            case ExpressionTag.LogicOrExpression: {
                this.instantiateLogicOrExpression(exp as LogicOrExpression);
                break;
            }
            case ExpressionTag.HoleExpression: {
                this.instantiateHoleExpression(exp as HoleExpression);
                break;
            }
            case ExpressionTag.MapEntryConstructorExpression: {
                this.instantiateMapEntryConstructorExpression(exp as MapEntryConstructorExpression);
                break;
            }
            case ExpressionTag.CallRefVariableExpression: {
                this.instantiateCallRefVariableExpression(exp as CallRefVariableExpression);
                break;
            }
            case ExpressionTag.CallRefThisExpression: {
                this.instantiateCallRefThisExpression(exp as CallRefThisExpression);
                break;
            }
            case ExpressionTag.CallRefSelfExpression: {
                this.instantiateCallRefSelfExpression(exp as CallRefSelfExpression);
                break;
            }
            default: {
                assert(false, "instantiateExpression - Unknown Expression kind");
            }
        }
    }

    private instantiateExpressionRHS(exp: RValueExpression) {
        const ttag = exp.tag;
        
        if(ttag === RValueExpressionTag.BaseExpression) {
            this.instantiateBaseRValueExpression((exp as BaseRValueExpression).exp);
        }
        else if(ttag === RValueExpressionTag.ConditionalValueExpression) {
            this.instantiateConditionalValueExpression(exp as ConditionalValueExpression);
        }
        else if(ttag === RValueExpressionTag.ShortCircuitAssignRHSExpression) {
            this.instantiateShortCircuitAssignRHSExpression(exp as ShortCircuitAssignRHSExpression);
        }
        else {
            assert(false, "Unknown RValueExpression kind");
        }

        this.instantiateTypeSignature(exp.rtype as TypeSignature, this.currentMapping);
    }

    private instantiateEmptyStatement(stmt: EmptyStatement) {
        return;
    }

    private instantiateVariableDeclarationStatement(stmt: VariableDeclarationStatement) {
        this.instantiateTypeSignature(stmt.vtype, this.currentMapping);
    }
    
    private instantiateVariableMultiDeclarationStatement(stmt: VariableMultiDeclarationStatement) {
        for(let i = 0; i < stmt.decls.length; ++i) {
            this.instantiateTypeSignature(stmt.decls[i].vtype, this.currentMapping);
        }
    }

    private instantiateVariableInitializationStatement(stmt: VariableInitializationStatement) {
        this.instantiateTypeSignature(stmt.actualtype as TypeSignature, this.currentMapping);
        this.instantiateExpressionRHS(stmt.exp);
    }

    private instantiateVariableMultiInitializationStatement(stmt: VariableMultiInitializationStatement) {
        /*
        for(let i = 0; i < stmt.decls.length; ++i) {
            if(!(stmt.decls[i].vtype instanceof AutoTypeSignature)) {
                this.instantiateTypeSignature(stmt.decls[i].vtype, this.currentMapping);
            }
            this.instantiateTypeSignature(stmt.actualtypes[i], this.currentMapping);
        }

        if(Array.isArray(stmt.exp)) {
            for(let i = 0; i < stmt.exp.length; ++i) {
                this.instantiateExpression(stmt.exp[i]); 
            }
        }
        else {
            this.instantiateExpressionRHS(stmt.exp);
        }
        */
       assert(false, "Not Implemented -- instantiateVariableMultiInitializationStatement");
    }

    private instantiateVariableAssignmentStatement(stmt: VariableAssignmentStatement) {
        this.instantiateTypeSignature(stmt.vtype as TypeSignature, this.currentMapping);
        this.instantiateExpressionRHS(stmt.exp);
    }

    private instantiateVariableMultiAssignmentStatement(stmt: VariableMultiAssignmentStatement) {
        /*
        if(Array.isArray(stmt.exp)) {
            for(let i = 0; i < stmt.exp.length; ++i) {
                this.instantiateExpression(stmt.exp[i]); 
            }
        }
        else {
            this.instantiateExpressionRHS(stmt.exp);
        }
        */
        assert(false, "Not Implemented -- instantiateVariableMultiAssignmentStatement");
    }

    private instantiateReturnVoidStatement(stmt: ReturnVoidStatement) {
        return;
    }

    private instantiateReturnSingleStatement(stmt: ReturnSingleStatement) {
        this.instantiateExpressionRHS(stmt.value);
        this.instantiateTypeSignature(stmt.rtype as TypeSignature, this.currentMapping);
    }

    private instantiateReturnMultiStatement(stmt: ReturnMultiStatement) {
        /*
        for(let i = 0; i < stmt.value.length; ++i) {
            this.instantiateExpression(stmt.value[i]);
        }

        for(let i = 0; i < stmt.rtypes.length; ++i) {
           this.instantiateTypeSignature(stmt.rtypes[i], this.currentMapping);
        }

        this.instantiateTypeSignature(new EListTypeSignature(stmt.sinfo, stmt.rtypes), this.currentMapping);
        */
        assert(false, "Not Implemented -- instantiateReturnMultiStatement");
    }

    private instantiateIfStatement(stmt: IfStatement) {
        this.instantiateITestGuardSet(stmt.cond);
        
        for(let i = 0; i < stmt.bbinds.length; ++i) {
            const bb = stmt.bbinds[i];
            if(bb.ttrue !== undefined) {
                this.instantiateTypeSignature(bb.ttrue, this.currentMapping);
            }
            if(bb.tfalse !== undefined) {
                this.instantiateTypeSignature(bb.tfalse, this.currentMapping);
            }
        }

        this.instantiateBlockStatement(stmt.trueBlock);
    }

    private instantiateIfElseStatement(stmt: IfElseStatement) {
        this.instantiateITestGuardSet(stmt.cond);
        
        for(let i = 0; i < stmt.bbinds.length; ++i) {
            const bb = stmt.bbinds[i];
            if(bb.ttrue !== undefined) {
                this.instantiateTypeSignature(bb.ttrue, this.currentMapping);
            }
            if(bb.tfalse !== undefined) {
                this.instantiateTypeSignature(bb.tfalse, this.currentMapping);
            }
        }

        this.instantiateBlockStatement(stmt.trueBlock);
        this.instantiateBlockStatement(stmt.falseBlock);
    }

    private instantiateIfElifElseStatement(stmt: IfElifElseStatement) {
        for(let i = 0; i < stmt.condflow.length; ++i) {
            this.instantiateExpression(stmt.condflow[i].cond);
            this.instantiateBlockStatement(stmt.condflow[i].block);
        }

        this.instantiateBlockStatement(stmt.elseflow);
    }

    private instantiateSwitchStatement(stmt: SwitchStatement) {
        /*
        this.instantiateExpression(stmt.sval);
        
        for (let i = 0; i < stmt.switchflow.length; ++i) {
            this.instantiateBlockStatement(stmt.switchflow[i].value);

            if(stmt.switchflow[i].lval !== undefined) {
                const slitexp = (stmt.switchflow[i].lval as LiteralExpressionValue).exp;
                this.instantiateExpression(slitexp);
            }
        }
        */
        assert(false, "Not Implemented -- instantiateSwitchStatement");
    }

    private instantiateMatchStatement(stmt: MatchStatement) {
        this.instantiateExpression(stmt.sval);
        
        for(let i = 0; i < stmt.matchflow.length; ++i) {
            this.instantiateBlockStatement(stmt.matchflow[i].value);

            if(stmt.matchflow[i].mtype !== undefined) {
                const mtype = stmt.matchflow[i].mtype as TypeSignature;
                this.instantiateTypeSignature(mtype, this.currentMapping);
            }
        }

        if(stmt.implicitFinalType !== undefined) {
            this.instantiateTypeSignature(stmt.implicitFinalType, this.currentMapping);
        }
    }

    private instantiateDispatchPatternStatement(stmt: DispatchPatternStatement) {
        assert(false, "Not implemented -- DispatchPatternStatement");
    }
    
    private instantiateDispatchTaskStatement(stmt: DispatchTaskStatement) {
        assert(false, "Not implemented -- DispatchTaskStatement");
    }

    private instantiateAbortStatement(stmt: AbortStatement) {
        return;
    }

    private instantiateDebugStatement(stmt: DebugStatement) {
        this.instantiateExpression(stmt.value);
    }

    private instantiateVoidRefCallStatement(stmt: VoidRefCallStatement) {
        this.instantiateExpression(stmt.exp);
    }

    private instantiateUpdateStatement(stmt: UpdateStatement) {
        this.instantiateExpression(stmt.vexp);
        
        for(let i = 0; i < stmt.updates.length; ++i) {
            this.instantiateExpression(stmt.updates[i][1]);
        }

        this.instantiateTypeSignature(stmt.updatetype as TypeSignature, this.currentMapping);

        for(let i = 0; i < stmt.updateinfo.length; ++i) {
            this.instantiateTypeSignature(stmt.updateinfo[i].fieldtype, this.currentMapping);
            this.instantiateTypeSignature(stmt.updateinfo[i].etype, this.currentMapping);
        }
    }

    private instantiateVarUpdateStatement(stmt: VarUpdateStatement) {
        this.instantiateUpdateStatement(stmt);
    }

    private instantiateThisUpdateStatement(stmt: ThisUpdateStatement) {
        this.instantiateUpdateStatement(stmt);
    }

    private instantiateSelfUpdateStatement(stmt: SelfUpdateStatement) {
        assert(false, "Not implemented -- SelfUpdateStatement");
    }

    private instantiateHoleStatement(stmt: HoleStatement) {
        assert(false, "Not implemented -- HoleStatement");
    }

    private instantiateTaskStatusStatement(stmt: TaskStatusStatement) {
        assert(false, "Not implemented -- TaskStatusStatement");
    }

    private instantiateTaskCheckAndHandleTerminationStatement(stmt: TaskCheckAndHandleTerminationStatement) {
        assert(false, "Not implemented -- TaskCheckAndHandleTerminationStatement");
    }

    private instantiateTaskYieldStatement(stmt: TaskYieldStatement) {
        assert(false, "Not implemented -- TaskYieldStatement");
    }

    private instantiateBlockStatement(stmt: BlockStatement) {
        for(let i = 0; i < stmt.statements.length; ++i) {
            this.instantiateStatement(stmt.statements[i]);
        }
    }

    private instantiateStatement(stmt: Statement) {
        switch(stmt.tag) {
            case StatementTag.EmptyStatement: {
                this.instantiateEmptyStatement(stmt as EmptyStatement);
                break;
            }
            case StatementTag.VariableDeclarationStatement: {
                this.instantiateVariableDeclarationStatement(stmt as VariableDeclarationStatement);
                break;
            }
            case StatementTag.VariableMultiDeclarationStatement: {
                this.instantiateVariableMultiDeclarationStatement(stmt as VariableMultiDeclarationStatement);
                break;
            }
            case StatementTag.VariableInitializationStatement: {
                this.instantiateVariableInitializationStatement(stmt as VariableInitializationStatement);
                break;
            }
            case StatementTag.VariableMultiInitializationStatement: {
                this.instantiateVariableMultiInitializationStatement(stmt as VariableMultiInitializationStatement);
                break;
            }
            case StatementTag.VariableAssignmentStatement: {
                this.instantiateVariableAssignmentStatement(stmt as VariableAssignmentStatement);
                break;
            }
            case StatementTag.VariableMultiAssignmentStatement: {
                this.instantiateVariableMultiAssignmentStatement(stmt as VariableMultiAssignmentStatement);
                break;
            }
            case StatementTag.ReturnVoidStatement: {
                this.instantiateReturnVoidStatement(stmt as ReturnVoidStatement);
                break;
            }
            case StatementTag.ReturnSingleStatement: {
                this.instantiateReturnSingleStatement(stmt as ReturnSingleStatement);
                break;
            }
            case StatementTag.ReturnMultiStatement: {
                this.instantiateReturnMultiStatement(stmt as ReturnMultiStatement);
                break;
            }
            case StatementTag.IfStatement: {
                this.instantiateIfStatement(stmt as IfStatement);
                break;
            }
            case StatementTag.IfElseStatement: {
                this.instantiateIfElseStatement(stmt as IfElseStatement);
                break;
            }
            case StatementTag.IfElifElseStatement: {
                this.instantiateIfElifElseStatement(stmt as IfElifElseStatement);
                break;
            }
            case StatementTag.SwitchStatement: {
                this.instantiateSwitchStatement(stmt as SwitchStatement);
                break;
            }
            case StatementTag.MatchStatement: {
                this.instantiateMatchStatement(stmt as MatchStatement);
                break;
            }
            case StatementTag.DispatchPatternStatement: {
                this.instantiateDispatchPatternStatement(stmt as DispatchPatternStatement);
                break;
            }
            case StatementTag.DispatchTaskStatement: {
                this.instantiateDispatchTaskStatement(stmt as DispatchTaskStatement);
                break;
            }
            case StatementTag.AbortStatement: {
                this.instantiateAbortStatement(stmt as AbortStatement);
                break;
            }
            case StatementTag.DebugStatement: {
                this.instantiateDebugStatement(stmt as DebugStatement);
                break;
            }
            case StatementTag.VoidRefCallStatement: {
                this.instantiateVoidRefCallStatement(stmt as VoidRefCallStatement);
                break;
            }
            case StatementTag.VarUpdateStatement: {
                this.instantiateVarUpdateStatement(stmt as VarUpdateStatement);
                break;
            }
            case StatementTag.ThisUpdateStatement: {
                this.instantiateThisUpdateStatement(stmt as ThisUpdateStatement);
                break;
            }
            case StatementTag.SelfUpdateStatement: {
                this.instantiateSelfUpdateStatement(stmt as SelfUpdateStatement);
                break;
            }
            case StatementTag.HoleStatement: {
                this.instantiateHoleStatement(stmt as HoleStatement);
                break;
            }
            case StatementTag.TaskStatusStatement: {
                this.instantiateTaskStatusStatement(stmt as TaskStatusStatement);
                break;
            }
            case StatementTag.TaskCheckAndHandleTerminationStatement: {
                this.instantiateTaskCheckAndHandleTerminationStatement(stmt as TaskCheckAndHandleTerminationStatement);
                break;
            }
            case StatementTag.TaskYieldStatement: {
                this.instantiateTaskYieldStatement(stmt as TaskYieldStatement);
                break;
            }
            case StatementTag.BlockStatement: {
                this.instantiateBlockStatement(stmt as BlockStatement);
                break;
            }
            default: {
                assert(false, `Unknown statement kind -- ${stmt.tag}`);
            }
        }
    }

    private instantiateBodyImplementation(body: BodyImplementation) {
        if((body instanceof AbstractBodyImplementation) || (body instanceof BuiltinBodyImplementation)) {
            return;
        }

        if(body instanceof HoleBodyImplementation) {
            if(body.samplesfile !== undefined) {
                this.instantiateExpression(body.samplesfile);
            }
        }
        else if(body instanceof ExpressionBodyImplementation) {
            this.instantiateExpression(body.exp);
        }
        else {
            assert(body instanceof StandardBodyImplementation);
            
            for(let i = 0; i < body.statements.length; ++i) {
                this.instantiateStatement(body.statements[i]);
            }
        }
    }

    private instantiateRequires(requires: PreConditionDecl[]) {
        for(let i = 0; i < requires.length; ++i) {
            const precond = requires[i];
            this.instantiateChkLogicExpression(precond.exp);
        }
    }

    private instantiateEnsures(eventtype: TypeSignature | undefined, ensures: PostConditionDecl[]) {
        if(eventtype !== undefined) {
            this.instantiateTypeSignature(eventtype, this.currentMapping);
        }
        
        for(let i = 0; i < ensures.length; ++i) {
            const postcond = ensures[i];
            this.instantiateChkLogicExpression(postcond.exp);
        }
    }

    private instantiateInvariants(invariants: InvariantDecl[]) {
        for(let i = 0; i < invariants.length; ++i) {
            const inv = invariants[i];
            this.instantiateChkLogicExpression(inv.exp);
        }
    }

    private instantiateValidates(validates: ValidateDecl[]) {
        for(let i = 0; i < validates.length; ++i) {
            const validate = validates[i];
            this.instantiateChkLogicExpression(validate.exp);
        }
    }

    private instantiateExplicitInvokeDeclSignature(idecl: ExplicitInvokeDecl) {
        for(let i = 0; i < idecl.params.length; ++i) {
            const p = idecl.params[i];
            
            this.instantiateTypeSignature(p.type, this.currentMapping);
            if(p.optDefaultValue !== undefined) {
                this.instantiateExpression(p.optDefaultValue);
            }
        }

        this.instantiateTypeSignature(idecl.resultType, this.currentMapping);
    }

    private instantiateExplicitInvokeDeclMetaData(idecl: ExplicitInvokeDecl, eventtype: TypeSignature | undefined) {
        this.instantiateRequires(idecl.preconditions);
        this.instantiateEnsures(eventtype, idecl.postconditions);
    }

    private instantiateExplicitAgentOrAPIDeclSignature(params: InvokeParameterDecl[], resultType: TypeSignature | undefined) {
        for(let i = 0; i < params.length; ++i) {
            const p = params[i];
            
            this.instantiateTypeSignature(p.type, this.currentMapping);
            if(p.optDefaultValue !== undefined) {
                this.instantiateExpression(p.optDefaultValue);
            }
        }

        if(resultType !== undefined) {
            this.instantiateTypeSignature(resultType, this.currentMapping);
        }
    }

    private instantiateExplicitAgentOrAPIDeclMetaData(preconditions: PreConditionDecl[], postconditions: PostConditionDecl[], eventtype: TypeSignature | undefined) {
        this.instantiateRequires(preconditions);
        this.instantiateEnsures(eventtype, postconditions);
    }

    private instantiateNamespaceFunctionDecl(ns: NamespaceDeclaration, fdecl: PendingNamespaceFunction) {
        this.instantiateNamespaceDeclaration(ns);

        this.currentMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
        if(fdecl.function.terms.length !== 0) {
            let tmap = new Map<string, TypeSignature>();
            fdecl.function.terms.forEach((t, ii) => {
                tmap.set(t.name, fdecl.instantiation[ii]);
            });

            this.currentMapping = TemplateNameMapper.createInitialMapping(tmap);
        }

        this.currentLambdaMapping = new Map<string, string>();
        for(let i = 0; i < fdecl.lambdas.length; ++i) {
            this.currentLambdaMapping.set(fdecl.lambdas[i].pname, fdecl.lambdas[i].psigkey);
        }

        this.instantiateExplicitInvokeDeclSignature(fdecl.function);
        this.instantiateExplicitInvokeDeclMetaData(fdecl.function, undefined);

        this.instantiateBodyImplementation(fdecl.function.body);

        const cnns = this.currentNSInstantiation as NamespaceInstantiationInfo;
        const rkey = computeResolveKeyForInvoke(fdecl.function.name, fdecl.function.terms.length, false, fdecl.function.params, fdecl.function.params.some((p) => p.type instanceof LambdaTypeSignature));
        
        fdecl.function.resolvename = rkey;
        if(!cnns.functionbinds.has(rkey)) {
            cnns.functionbinds.set(rkey, []);
        }

        const ikey = computeInvokeKeyForNamespaceFunction(ns, fdecl.function, fdecl.instantiation, fdecl.lambdas);
        (cnns.functionbinds.get(rkey) as InvokeInstantiationInfo[]).push(new InvokeInstantiationInfo(ikey, this.currentMapping, fdecl.lambdas, this.lambdamap, this.callinstmap, undefined));

        this.currentMapping = undefined;
        this.currentLambdaMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
    }

    private instantiateTypeFunctionDecl(tdecl: AbstractNominalTypeDecl, fdecl: PendingTypeFunction) {
        const nskey = tdecl.ns.emit();
        this.currentNSInstantiation = this.instantiation.find((nsi) => nsi.ns.emit() === nskey);
        const typeinst = ((this.currentNSInstantiation as NamespaceInstantiationInfo).typebinds.get(tdecl.name) as TypeInstantiationInfo[]).find((ti) => ti.tkey === fdecl.type.tkeystr) as TypeInstantiationInfo;

        this.currentMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
        if(fdecl.function.terms.length === 0) {
            this.currentMapping = typeinst.binds;
        }
        else {
            let tmap = new Map<string, TypeSignature>();
            fdecl.function.terms.forEach((t, ii) => {
                tmap.set(t.name, fdecl.instantiation[ii])
            });

            this.currentMapping = TemplateNameMapper.tryMerge(typeinst.binds, TemplateNameMapper.createInitialMapping(tmap));
        }

        this.currentLambdaMapping = new Map<string, string>();
        for(let i = 0; i < fdecl.lambdas.length; ++i) {
            this.currentLambdaMapping.set(fdecl.lambdas[i].pname, fdecl.lambdas[i].psigkey);
        }

        this.instantiateExplicitInvokeDeclSignature(fdecl.function);
        this.instantiateExplicitInvokeDeclMetaData(fdecl.function, undefined);

        this.instantiateBodyImplementation(fdecl.function.body);

        const rkey = computeResolveKeyForInvoke(fdecl.function.name, fdecl.function.terms.length, false, fdecl.function.params, fdecl.function.params.some((p) => p.type instanceof LambdaTypeSignature));

        fdecl.function.resolvename = rkey;
        if(!typeinst.functionbinds.has(rkey)) {
            typeinst.functionbinds.set(rkey, []);
        }

        const ikey = computeInvokeKeyForTypeFunction(fdecl.type, fdecl.function, fdecl.instantiation, fdecl.lambdas);
        (typeinst.functionbinds.get(rkey) as InvokeInstantiationInfo[]).push(new InvokeInstantiationInfo(ikey, this.currentMapping, fdecl.lambdas, this.lambdamap, this.callinstmap, undefined));

        this.currentMapping = undefined;
        this.currentLambdaMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
    }

    private instantiateMethodDecl(tdecl: AbstractNominalTypeDecl, mdecl: PendingTypeMethod) {
        const nskey = tdecl.ns.emit();
        this.currentNSInstantiation = this.instantiation.find((nsi) => nsi.ns.emit() === nskey);
        const typeinst = ((this.currentNSInstantiation as NamespaceInstantiationInfo).typebinds.get(tdecl.name) as TypeInstantiationInfo[]).find((ti) => ti.tkey === mdecl.type.tkeystr) as TypeInstantiationInfo;

        this.currentMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
        if(mdecl.method.terms.length === 0) {
            this.currentMapping = typeinst.binds;
        }
        else {
            let tmap = new Map<string, TypeSignature>();
            mdecl.method.terms.forEach((t, ii) => {
                tmap.set(t.name, mdecl.instantiation[ii])
            });

            this.currentMapping = TemplateNameMapper.tryMerge(typeinst.binds, TemplateNameMapper.createInitialMapping(tmap));
        }

        this.currentLambdaMapping = new Map<string, string>();
        for(let i = 0; i < mdecl.lambdas.length; ++i) {
            this.currentLambdaMapping.set(mdecl.lambdas[i].pname, mdecl.lambdas[i].psigkey);
        }

        this.instantiateExplicitInvokeDeclSignature(mdecl.method);
        this.instantiateExplicitInvokeDeclMetaData(mdecl.method, undefined);

        this.instantiateBodyImplementation(mdecl.method.body);

        const rkey = computeResolveKeyForInvoke(mdecl.method.name, mdecl.method.terms.length, mdecl.method.isThisRef, mdecl.method.params, mdecl.method.params.some((p) => p.type instanceof LambdaTypeSignature));
        
        mdecl.method.resolvename = rkey;
        if(!typeinst.methodbinds.has(rkey)) {
            typeinst.methodbinds.set(rkey, []);
        }

        const ikey = computeInvokeKeyForTypeMethod(mdecl.type, mdecl.method, mdecl.instantiation, mdecl.lambdas);
        (typeinst.methodbinds.get(rkey) as InvokeInstantiationInfo[]).push(new InvokeInstantiationInfo(ikey, this.currentMapping, mdecl.lambdas, this.lambdamap, this.callinstmap, mdecl.prepostikey));

        this.currentMapping = undefined;
        this.currentLambdaMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
    }

    private instantiateTaskActionDecl(tdecl: AbstractNominalTypeDecl, adecl: PendingTaskAction) {
        const nskey = tdecl.ns.emit();
        this.currentNSInstantiation = this.instantiation.find((nsi) => nsi.ns.emit() === nskey);
        const typeinst = ((this.currentNSInstantiation as NamespaceInstantiationInfo).typebinds.get(tdecl.name) as TypeInstantiationInfo[]).find((ti) => ti.tkey === adecl.type.tkeystr) as TypeInstantiationInfo;

        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
        this.currentMapping = typeinst.binds;
        
        this.currentLambdaMapping = new Map<string, string>();

        this.instantiateExplicitInvokeDeclSignature(adecl.action);
        this.instantiateExplicitInvokeDeclMetaData(adecl.action, undefined);

        this.instantiateBodyImplementation(adecl.action.body);

        const rkey = computeResolveKeyForInvoke(adecl.action.name, adecl.action.terms.length, false, adecl.action.params, adecl.action.params.some((p) => p.type instanceof LambdaTypeSignature));
        
        adecl.action.resolvename = rkey;
        if(!typeinst.taskactionbinds.has(rkey)) {
            typeinst.taskactionbinds.set(rkey, []);
        }

        const ikey = computeInvokeKeyForTaskAction(adecl.type, adecl.action);
        (typeinst.taskactionbinds.get(rkey) as InvokeInstantiationInfo[]).push(new InvokeInstantiationInfo(ikey, this.currentMapping, [], this.lambdamap, this.callinstmap, ikey));

        this.currentMapping = undefined;
        this.currentLambdaMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
    }

    private instantiateConstMemberDecls(tdecl: AbstractNominalTypeDecl, mdecls: ConstMemberDecl[]) {
        for(let i = 0; i < mdecls.length; ++i) {
            const m = mdecls[i];

            this.instantiateTypeSignature(m.declaredType, this.currentMapping);
            this.instantiateExpression(m.value);
        }
    }

    private instantiateMemberFieldDecls(fdecls: MemberFieldDecl[]) {
        for(let i = 0; i < fdecls.length; ++i) {
            const f = fdecls[i];
            
            this.instantiateTypeSignature(f.declaredType, this.currentMapping);
            if(f.defaultValue !== undefined) {
                this.instantiateExpression(f.defaultValue);
            }
        }
    }

    private instantiateProvides(provides: TypeSignature[]) {
        for(let i = 0; i < provides.length; ++i) {
            const p = provides[i];
            this.instantiateTypeSignature(p, this.currentMapping);
        }
    }

    private instantiateAbstractNominalTypeDeclHelper(pdecl: PendingNominalTypeDecl, terms: string[], optfdecls: MemberFieldDecl[] | undefined, optreqtypes: TypeSignature[] | undefined) {
        this.currentMapping = undefined;
        if(terms.length !== 0) {
            let tmap = new Map<string, TypeSignature>();
            terms.forEach((t, ii) => {
                tmap.set(t, pdecl.instantiation[ii])
            });

            this.currentMapping = TemplateNameMapper.createInitialMapping(tmap)
        }

        this.instantiateProvides(pdecl.type.provides);

        //check if the type has any supertypes that implement virtual or abstract methods
        const vvopts = pdecl.type.saturatedProvides.filter((pp) => (pp instanceof NominalTypeSignature) && (pp.decl instanceof AbstractNominalTypeDecl) && pp.decl.methods.some((mm) => mm.attributes.some((aa) => aa.name === "virtual") || mm.attributes.some((aa) => aa.name === "abstract")));
        if(!(pdecl.type instanceof AbstractConceptTypeDecl) && vvopts.length !== 0 && !this.instantiatedVTypeDefs.some((ivtd) => ivtd.tsig.tkeystr === pdecl.tkey)) {
            const tterms = pdecl.type.terms.map((tt) => (this.currentMapping as TemplateNameMapper).resolveTemplateMapping(new TemplateTypeSignature(pdecl.type.sinfo, tt.name)));
            const vsupers = vvopts.map((pp) => this.currentMapping !== undefined ? pp.remapTemplateBindings(this.currentMapping) : pp);
            this.instantiatedVTypeDefs.push({ tsig: pdecl.tsig, tmapping: this.currentMapping, tdecl: pdecl.type, vsupers: vsupers, terms: tterms });
        }

        if(optreqtypes !== undefined) {
            for(let i = 0; i < optreqtypes.length; ++i) {
                this.instantiateTypeSignature(optreqtypes[i], this.currentMapping);
            }
        }

        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();

        //make sure all of the invariants on this typecheck
        this.instantiateInvariants(pdecl.type.invariants);
        this.instantiateValidates(pdecl.type.validates);
        
        this.instantiateConstMemberDecls(pdecl.type, pdecl.type.consts);

        if(optfdecls !== undefined) {
            this.instantiateMemberFieldDecls(optfdecls);
        }

        const cnns = this.currentNSInstantiation as NamespaceInstantiationInfo;
        if(!cnns.typebinds.has(pdecl.type.name)) {
            cnns.typebinds.set(pdecl.type.name, []);
        }
        const bbl = cnns.typebinds.get(pdecl.type.name) as TypeInstantiationInfo[];

        if(terms.length === 0) {
            bbl.push(new TypeInstantiationInfo(pdecl.tkey, pdecl.tsig, undefined, this.lambdamap, this.callinstmap));
        }
        else {
            bbl.push(new TypeInstantiationInfo(pdecl.tkey, pdecl.tsig, this.currentMapping as TemplateNameMapper, this.lambdamap, this.callinstmap));
            this.currentMapping = undefined;
        }

        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
    }

    private instantiateEnumTypeDecl(pdecl: PendingNominalTypeDecl) {
        this.instantiateAbstractNominalTypeDeclHelper(pdecl, [], undefined, undefined);
    }

    private instantiateTypedeclTypeDecl(tdecl: TypedeclTypeDecl, pdecl: PendingNominalTypeDecl) {
        this.instantiateAbstractNominalTypeDeclHelper(pdecl, [], undefined, [tdecl.valuetype]);

        if(tdecl.optofexp !== undefined) {
            this.instantiateExpression(tdecl.optofexp);
        }
    }

    private instantiateInteralSimpleTypeDeclHelper(pdecl: PendingNominalTypeDecl, terms: string[], optreqtypes: TypeSignature[] | undefined) {
        this.instantiateAbstractNominalTypeDeclHelper(pdecl, terms, undefined, optreqtypes);
    }

    private instantiatePrimitiveEntityTypeDecl(pdecl: PendingNominalTypeDecl) {
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, [], undefined);
    }

    private instantiateOkTypeDecl(pdecl: PendingNominalTypeDecl) {
        const stypes = [
            new NominalTypeSignature(pdecl.type.sinfo, undefined, this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "Result") as ResultTypeDecl, pdecl.instantiation),
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T", "E"], stypes)
    }

    private instantiateFailTypeDecl(pdecl: PendingNominalTypeDecl) {
        const stypes = [
            new NominalTypeSignature(pdecl.type.sinfo, undefined, this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "Result") as ResultTypeDecl, pdecl.instantiation),
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T", "E"], stypes);
    }

    private instantiateAPIErrorTypeDecl(pdecl: PendingNominalTypeDecl) {
        const stypes = [
            new NominalTypeSignature(pdecl.type.sinfo, undefined, this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "APIResult") as ResultTypeDecl, pdecl.instantiation),
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], stypes);
    }

    private instantiateAPIRejectedTypeDecl(pdecl: PendingNominalTypeDecl) {
        const stypes = [
            new NominalTypeSignature(pdecl.type.sinfo, undefined, this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "APIResult") as ResultTypeDecl, pdecl.instantiation),
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], stypes);
    }

    private instantiateAPIDeniedTypeDecl(pdecl: PendingNominalTypeDecl) {
        const stypes = [
            new NominalTypeSignature(pdecl.type.sinfo, undefined, this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "APIResult") as ResultTypeDecl, pdecl.instantiation),
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], stypes);
    }

    private instantiateAPIDroppedTypeDecl(pdecl: PendingNominalTypeDecl) {
        const stypes = [
            new NominalTypeSignature(pdecl.type.sinfo, undefined, this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "APIResult") as ResultTypeDecl, pdecl.instantiation),
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], stypes);
    }

    private instantiateAPISuccessTypeDecl(pdecl: PendingNominalTypeDecl) {
        const stypes = [
            new NominalTypeSignature(pdecl.type.sinfo, undefined, this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "APIResult") as ResultTypeDecl, pdecl.instantiation),
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], stypes);
    }

    private instantiateSomeTypeDecl(pdecl: PendingNominalTypeDecl) {
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], undefined);
    }

    private instantiateMapEntryTypeDecl(pdecl: PendingNominalTypeDecl) {
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["K", "V"], undefined);
    }

    private instantiateListTypeDecl(pdecl: PendingNominalTypeDecl) {
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], undefined);
    }

    private instantiateStackTypeDecl(pdecl: PendingNominalTypeDecl) {
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], undefined);
    }

    private instantiateQueueTypeDecl(pdecl: PendingNominalTypeDecl) {
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], undefined);
    }

    private instantiateSetTypeDecl(pdecl: PendingNominalTypeDecl) {
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], undefined);
    }

    private instantiateMapTypeDecl(tdecl: MapTypeDecl, pdecl: PendingNominalTypeDecl) {
        const metype = [
            new NominalTypeSignature(tdecl.sinfo, undefined, this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "MapEntry") as MapEntryTypeDecl, pdecl.instantiation)
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["K", "V"],  metype);
    }

    private instantiateEventListTypeDecl(pdecl: PendingNominalTypeDecl) {
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], undefined);
    }

    private instantiateEntityTypeDecl(tdecl: EntityTypeDecl, pdecl: PendingNominalTypeDecl) {
        this.instantiateAbstractNominalTypeDeclHelper(pdecl, tdecl.terms.map((tt) => tt.name), tdecl.fields, undefined);
    }

    private instantiateOptionTypeDecl(tdecl: OptionTypeDecl, pdecl: PendingNominalTypeDecl) {
        const stypes = [
            this.getWellKnownType("None"),
            new NominalTypeSignature(tdecl.sinfo, undefined, this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "Some") as SomeTypeDecl, pdecl.instantiation)
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], stypes);
    }

    private instantiateResultTypeDecl(tdecl: ResultTypeDecl, pdecl: PendingNominalTypeDecl) {
        const stypes = [
            new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.nestedEntityDecls[0], pdecl.instantiation),
            new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.nestedEntityDecls[1], pdecl.instantiation)
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T", "E"], stypes);
    }

    private instantiateAPIResultTypeDecl(tdecl: APIResultTypeDecl, pdecl: PendingNominalTypeDecl) {
        const stypes = [
            new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.nestedEntityDecls[0], pdecl.instantiation),
            new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.nestedEntityDecls[1], pdecl.instantiation),
            new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.nestedEntityDecls[2], pdecl.instantiation),
            new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.nestedEntityDecls[3], pdecl.instantiation),
            new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.nestedEntityDecls[4], pdecl.instantiation)
        ];
        this.instantiateInteralSimpleTypeDeclHelper(pdecl, ["T"], stypes);
    }

    private instantiateConceptTypeDecl(tdecl: ConceptTypeDecl, pdecl: PendingNominalTypeDecl) {
        this.instantiateAbstractNominalTypeDeclHelper(pdecl, tdecl.terms.map((tt) => tt.name), tdecl.fields, undefined);
    }

    private instantiateDatatypeMemberEntityTypeDecl(tdecl: DatatypeMemberEntityTypeDecl, pdecl: PendingNominalTypeDecl) {
        this.instantiateAbstractNominalTypeDeclHelper(pdecl, tdecl.terms.map((tt) => tt.name), tdecl.fields, undefined);
    }

    private instantiateDatatypeTypeDecl(tdecl: DatatypeTypeDecl, pdecl: PendingNominalTypeDecl) {
        const stypes = tdecl.associatedMemberEntityDecls.map((dd) => new NominalTypeSignature(tdecl.sinfo, undefined, dd, pdecl.instantiation));
        
        this.instantiateAbstractNominalTypeDeclHelper(pdecl, tdecl.terms.map((tt) => tt.name), tdecl.fields, stypes);
    }

    private instantiateConfigurationParameters(tconfig: TaskConfiguration) {
        assert(tconfig.priority === undefined && tconfig.retry === undefined && tconfig.timeout === undefined, "Not implemented -- instantiateConfigInformation");
    }

    private instantiatestatusinfo(status: TypeSignature[]) {
        assert(status.length === 0, "Not implemented -- instantiateStatusInformation");
    }

    private instantiateenvreqs(envreqs: EnvironmentVariableInformation[]) {
        for(let i = 0; i < envreqs.length; i++) {
            this.instantiateTypeSignature(envreqs[i].evtype, this.currentMapping);

            if(envreqs[i].optdefault !== undefined) {
                this.instantiateExpression(envreqs[i].optdefault as Expression);
            }
        }
    }

    private instantiateresourcereqs(resourcereqs: ResourceInformation) {
        assert(resourcereqs.pathglobs.length === 0, "Not implemented -- instantiateResourceRequirements");
    }

    private instantiateeventinfo(eventinfo: TypeSignature[]) {
        assert(eventinfo.length === 0, "Not implemented -- instantiateEventInformation");
    }

    private instantiateAPIDecl(ns: NamespaceDeclaration, adecl: PendingAgentOrAPIInvoke) {
        this.instantiateNamespaceDeclaration(ns);
        const aadecl = adecl.aainvkoke as APIDecl;

        this.currentMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
        if(aadecl.terms.length !== 0) {
            let tmap = new Map<string, TypeSignature>();
            aadecl.terms.forEach((t, ii) => {
                tmap.set(t.name, adecl.instantiation[ii]);
            });

            this.currentMapping = TemplateNameMapper.createInitialMapping(tmap);
        }

        this.currentLambdaMapping = new Map<string, string>();

        this.instantiatestatusinfo(aadecl.statusinfo);
        this.instantiateenvreqs(aadecl.envreqs);
        this.instantiateresourcereqs(aadecl.resourcereqs);
        this.instantiateConfigurationParameters(aadecl.configs);

        this.instantiateTypeSignature(aadecl.resultType, this.currentMapping);
        if(aadecl.eventType !== undefined) {
            this.instantiateTypeSignature(aadecl.eventType, this.currentMapping);
        }

        this.instantiateExplicitAgentOrAPIDeclSignature(aadecl.params, aadecl.resultType);
        this.instantiateExplicitAgentOrAPIDeclMetaData(aadecl.preconditions, aadecl.postconditions, aadecl.eventType);

        this.instantiateBodyImplementation(aadecl.body);

        const cnns = this.currentNSInstantiation as NamespaceInstantiationInfo;
        const rkey = computeResolveKeyForInvoke(aadecl.name, 0, false, aadecl.params, false);
        
        aadecl.resolvename = rkey;
        if(!cnns.apiagentbinds.has(rkey)) {
            cnns.apiagentbinds.set(rkey, []);
        }

        const ikey = computeInvokeKeyForAPIDecl(ns, aadecl, adecl.instantiation);
        (cnns.apiagentbinds.get(rkey) as InvokeInstantiationInfo[]).push(new InvokeInstantiationInfo(ikey, this.currentMapping, [], this.lambdamap, this.callinstmap, undefined));

        this.currentMapping = undefined;
        this.currentLambdaMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
    }

    private instantiateAgentDecl(ns: NamespaceDeclaration, adecl: PendingAgentOrAPIInvoke) {
        this.instantiateNamespaceDeclaration(ns);
        const aadecl = adecl.aainvkoke as AgentDecl;

        this.currentMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
        if(aadecl.terms.length !== 0) {
            let tmap = new Map<string, TypeSignature>();
            aadecl.terms.forEach((t, ii) => {
                tmap.set(t.name, adecl.instantiation[ii]);
            });

            this.currentMapping = TemplateNameMapper.createInitialMapping(tmap);
        }

        this.currentLambdaMapping = new Map<string, string>();

        this.instantiatestatusinfo(aadecl.statusinfo);
        this.instantiateenvreqs(aadecl.envreqs);
        this.instantiateresourcereqs(aadecl.resourcereqs);
        this.instantiateConfigurationParameters(aadecl.configs);

        this.instantiateTypeSignature(aadecl.resultType, this.currentMapping);
        if(aadecl.eventType !== undefined) {
            this.instantiateTypeSignature(aadecl.eventType, this.currentMapping);
        }

        this.instantiateExplicitAgentOrAPIDeclSignature(aadecl.params, aadecl.resultType);
        this.instantiateExplicitAgentOrAPIDeclMetaData(aadecl.preconditions, aadecl.postconditions, aadecl.eventType);

        this.instantiateBodyImplementation(aadecl.body);

        const cnns = this.currentNSInstantiation as NamespaceInstantiationInfo;
        const rkey = computeResolveKeyForInvoke(aadecl.name, 0, false, aadecl.params, false);
        
        aadecl.resolvename = rkey;
        if(!cnns.apiagentbinds.has(rkey)) {
            cnns.apiagentbinds.set(rkey, []);
        }

        const ikey = computeInvokeKeyForAgentDecl(ns, aadecl, adecl.instantiation);
        (cnns.apiagentbinds.get(rkey) as InvokeInstantiationInfo[]).push(new InvokeInstantiationInfo(ikey, this.currentMapping, [], this.lambdamap, this.callinstmap, undefined));

        this.currentMapping = undefined;
        this.currentLambdaMapping = undefined;
        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
    }

    private instantiateTaskDecl(ns: NamespaceDeclaration, tdecl: TaskDecl, pdecl: PendingNominalTypeDecl) {
        this.instantiateNamespaceDeclaration(ns);

        this.currentMapping = undefined;
        if(tdecl.terms.length !== 0) {
            let tmap = new Map<string, TypeSignature>();
            tdecl.terms.forEach((t, ii) => {
                tmap.set(tdecl.name, pdecl.instantiation[ii])
            });

            this.currentMapping = TemplateNameMapper.createInitialMapping(tmap)
        }

        this.instantiateProvides(pdecl.type.provides);

        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();

        //make sure all of the invariants on this typecheck
        this.instantiateInvariants(pdecl.type.invariants);
        this.instantiateValidates(pdecl.type.validates);
        
        this.instantiateConstMemberDecls(pdecl.type, pdecl.type.consts);

        this.instantiateMemberFieldDecls(tdecl.fields);

        this.instantiateConfigurationParameters(tdecl.configs);

        this.instantiatestatusinfo(tdecl.statusinfo);
        this.instantiateenvreqs(tdecl.envreqs);
        this.instantiateresourcereqs(tdecl.resourcereqs);
        this.instantiateeventinfo(tdecl.eventinfo);

        //instantiate the start method for this task
        const startm = tdecl.actions.find((m) => m.name === "start") as TaskActionDecl;
        this.instantiateTaskAction(pdecl.tsig, startm);

        //instantiate the complate method for this task
        const completem = tdecl.actions.find((m) => m.name === "oncomplete");
        if(completem !== undefined) {
            this.instantiateTaskAction(pdecl.tsig, completem);
        }
        const onabort = tdecl.actions.find((m) => m.name === "onabort");
        if(onabort !== undefined) {
            this.instantiateTaskAction(pdecl.tsig, onabort);
        }
        const onfailure = tdecl.actions.find((m) => m.name === "onfailure");
        if(onfailure !== undefined) {
            this.instantiateTaskAction(pdecl.tsig, onfailure);
        }

        const cnns = this.currentNSInstantiation as NamespaceInstantiationInfo;
        if(!cnns.typebinds.has(pdecl.type.name)) {
            cnns.typebinds.set(pdecl.type.name, []);
        }

        const bbl = cnns.typebinds.get(pdecl.type.name) as TypeInstantiationInfo[];

        const terms = tdecl.terms.map((tt) => tt.name);
        if(terms.length === 0) {
            bbl.push(new TypeInstantiationInfo(pdecl.tkey, pdecl.tsig, undefined, this.lambdamap, this.callinstmap));
        }
        else {
            bbl.push(new TypeInstantiationInfo(pdecl.tkey, pdecl.tsig, this.currentMapping as TemplateNameMapper, this.lambdamap, this.callinstmap));
            this.currentMapping = undefined;
        }

        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
    }

    private instantiateNamespaceConstDecls(ns: NamespaceDeclaration, cdecls: NamespaceConstDecl[]) {
        this.instantiateNamespaceDeclaration(ns);

        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();

        for(let i = 0; i < cdecls.length; ++i) {
            const m = cdecls[i];

            this.instantiateTypeSignature(m.declaredType, this.currentMapping);
            this.instantiateExpression(m.value);
        }

        this.lambdamap.forEach((value, key) => {
            (this.currentNSInstantiation as NamespaceInstantiationInfo).lambdacons.set(key, value);
        });
        (this.currentNSInstantiation as NamespaceInstantiationInfo).monoinvids.forEach((value, key) => {
            (this.currentNSInstantiation as NamespaceInstantiationInfo).monoinvids.set(key, value);
        });

        this.lambdamap = new Map<number, string>();
        this.callinstmap = new Map<number, [string, string]>();
    }

    private instantiateNamespaceTypeDecl(ns: NamespaceDeclaration, pdecl: PendingNominalTypeDecl) {
        this.instantiateNamespaceDeclaration(ns);

        const tt = pdecl.type;
        if(tt instanceof EnumTypeDecl) {
            this.instantiateEnumTypeDecl(pdecl);
        }
        else if(tt instanceof TypedeclTypeDecl) {
            this.instantiateTypedeclTypeDecl(tt, pdecl);
        }
        else if(tt instanceof PrimitiveEntityTypeDecl) {
            this.instantiatePrimitiveEntityTypeDecl(pdecl);
        }
        else if(tt instanceof OkTypeDecl) {
            this.instantiateOkTypeDecl(pdecl);
        }
        else if(tt instanceof FailTypeDecl) {
            this.instantiateFailTypeDecl(pdecl);
        }
        else if(tt instanceof APIErrorTypeDecl) {
            this.instantiateAPIErrorTypeDecl(pdecl);
        }
        else if(tt instanceof APIRejectedTypeDecl) {
            this.instantiateAPIRejectedTypeDecl(pdecl);
        }
        else if(tt instanceof APIDeniedTypeDecl) {
            this.instantiateAPIDeniedTypeDecl(pdecl);
        }
        else if(tt instanceof APIDroppedTypeDecl) {
            this.instantiateAPIDroppedTypeDecl(pdecl);
        }
        else if(tt instanceof APISuccessTypeDecl) {
            this.instantiateAPISuccessTypeDecl(pdecl);
        }
        else if(tt instanceof SomeTypeDecl) {
            this.instantiateSomeTypeDecl(pdecl);
        }
        else if(tt instanceof MapEntryTypeDecl) {
            this.instantiateMapEntryTypeDecl(pdecl);
        }
        else if(tt instanceof ListTypeDecl) {
            this.instantiateListTypeDecl(pdecl);
        }
        else if(tt instanceof StackTypeDecl) {
            this.instantiateStackTypeDecl(pdecl);
        }
        else if(tt instanceof QueueTypeDecl) {
            this.instantiateQueueTypeDecl(pdecl);
        }
        else if(tt instanceof SetTypeDecl) {
            this.instantiateSetTypeDecl(pdecl);
        }
        else if(tt instanceof MapTypeDecl) {
            this.instantiateMapTypeDecl(tt, pdecl);
        }
        else if(tt instanceof EventListTypeDecl) {
            this.instantiateEventListTypeDecl(pdecl);
        }
        else if(tt instanceof EntityTypeDecl) {
            this.instantiateEntityTypeDecl(tt, pdecl);
        }
        else if(tt instanceof OptionTypeDecl) {
            this.instantiateOptionTypeDecl(tt, pdecl);
        }
        else if(tt instanceof ResultTypeDecl) {
            this.instantiateResultTypeDecl(tt, pdecl);
        }
        else if(tt instanceof APIResultTypeDecl) {
            this.instantiateAPIResultTypeDecl(tt, pdecl);
        }
        else if(tt instanceof ConceptTypeDecl) {
            this.instantiateConceptTypeDecl(tt, pdecl);

            if(tt.terms.length === 0) {
                const ttsig = new NominalTypeSignature(SourceInfo.implicitSourceInfo(), undefined, tt, []);
                const ntpt = ns.typedecls.filter((tt) => tt.terms.length === 0 && tt.saturatedProvides.some((sp) => sp.tkeystr === ttsig.tkeystr));
                
                for(let i = 0; i < ntpt.length; ++i) {
                    const nnsig = new NominalTypeSignature(SourceInfo.implicitSourceInfo(), undefined, ntpt[i], []);
                    this.instantiateTypeSignature(nnsig, undefined);
                }
            }
        }
        else if(tt instanceof DatatypeMemberEntityTypeDecl) {
            this.instantiateDatatypeMemberEntityTypeDecl(tt, pdecl);
        }
        else if(tt instanceof DatatypeTypeDecl) {
            this.instantiateDatatypeTypeDecl(tt, pdecl);
        }
        else {
            assert(false, "Unknown type decl kind");
        }
    }

    private instantiateNamespaceDeclaration(decl: NamespaceDeclaration) {
        const nskey = decl.fullnamespace.emit();
        const nns = this.instantiation.find((nsi) => nsi.ns.emit() === nskey);
        if(nns !== undefined) {
            this.currentNSInstantiation = nns;
        }
        else {
            this.currentNSInstantiation = new NamespaceInstantiationInfo(decl.fullnamespace);
            this.instantiation.push(this.currentNSInstantiation);
        }
    }

    private shouldInstantiateAsRootType(tdecl: AbstractNominalTypeDecl): boolean {
        return tdecl.terms.length === 0 && tdecl.attributes.find((attr) => attr.name === "public") !== undefined; 
    }

    private shouldInstantiateAsRootInvoke(idecl: NamespaceFunctionDecl): boolean {
        return idecl.terms.length === 0 && idecl.attributes.find((attr) => attr.name === "public") !== undefined; 
    }

    private shouldInstantiateAsRootAgent(idecl: AgentDecl): boolean {
        return idecl.terms.length === 0 && idecl.attributes.find((attr) => attr.name === "public") !== undefined; 
    }

    private shouldInstantiateAsRootAPI(idecl: APIDecl): boolean {
        return idecl.terms.length === 0 && idecl.attributes.find((attr) => attr.name === "public") !== undefined; 
    }

    private shouldInstantiateAsRootTask(tdecl: TaskDecl): boolean {
        return tdecl.terms.length === 0 && tdecl.attributes.find((attr) => attr.name === "public") !== undefined; 
    }

    private instantiateRootNamespaceDeclaration(decl: NamespaceDeclaration) {
        this.instantiateNamespaceConstDecls(decl, decl.consts);

        for(let i = 0; i < decl.functions.length; ++i) {
            if(this.shouldInstantiateAsRootInvoke(decl.functions[i])) {
                const ikey = computeInvokeKeyForNamespaceFunction(decl, decl.functions[i], [], []);
                this.pendingNamespaceFunctions.push(new PendingNamespaceFunction(decl, decl.functions[i], [], [], ikey));
            }
        }

        for(let i = 0; i < decl.typedecls.length; ++i) {
            if(this.shouldInstantiateAsRootType(decl.typedecls[i])) {
                const tsig = new NominalTypeSignature(SourceInfo.implicitSourceInfo(), undefined, decl.typedecls[i], []);
                this.pendingNominalTypeDecls.push(new PendingNominalTypeDecl(tsig.tkeystr, tsig, decl.typedecls[i], []));
            }
        }

        for(let i = 0; i < decl.apis.length; ++i) {
            if(this.shouldInstantiateAsRootAPI(decl.apis[i])) {
                const akey = computeInvokeKeyForAPIDecl(decl, decl.apis[i], []);
                this.pendingAgentsAndAPIs.push(new PendingAgentOrAPIInvoke(decl, decl.apis[i], [], akey));
            }
        }

        for(let i = 0; i < decl.agents.length; ++i) {
            if(this.shouldInstantiateAsRootAgent(decl.agents[i])) {
                const akey = computeInvokeKeyForAgentDecl(decl, decl.agents[i], []);
                this.pendingAgentsAndAPIs.push(new PendingAgentOrAPIInvoke(decl, decl.agents[i], [], akey));
            }
        }

        for(let i = 0; i < decl.tasks.length; ++i) {
            if(this.shouldInstantiateAsRootTask(decl.tasks[i])) {
                const tsig = new NominalTypeSignature(SourceInfo.implicitSourceInfo(), undefined, decl.tasks[i], []);
                this.pendingNominalTypeDecls.push(new PendingNominalTypeDecl(tsig.tkeystr, tsig, decl.tasks[i], []));
            }
        }

        for(let i = 0; i < decl.subns.length; ++i) {
            this.instantiateRootNamespaceDeclaration(decl.subns[i]);
        }
    }

    private shouldInstantiateAsRootInvokeForTest(idecl: NamespaceFunctionDecl): boolean {
        return idecl.terms.length === 0 && (idecl.fkind === "chktest" || idecl.fkind === "errtest" || idecl.fkind === "example");
    }

    private instantiateRootNamespaceDeclarationForTest(decl: NamespaceDeclaration) {
        for(let i = 0; i < decl.functions.length; ++i) {
            if(this.shouldInstantiateAsRootInvokeForTest(decl.functions[i])) {
                const ikey = computeInvokeKeyForNamespaceFunction(decl, decl.functions[i], [], []);
                this.pendingNamespaceFunctions.push(new PendingNamespaceFunction(decl, decl.functions[i], [], [], ikey));
            }
        }

        for(let i = 0; i < decl.subns.length; ++i) {
            this.instantiateRootNamespaceDeclarationForTest(decl.subns[i]);
        }
    }

    private hasPendingWork(): boolean {
        if(this.pendingNominalTypeDecls.length !== 0) {
            return true;
        }
        
        return this.pendingNamespaceFunctions.length !== 0 || this.pendingTypeFunctions.length !== 0 || this.pendingAgentsAndAPIs.length !== 0 || this.pendingTypeMethods.length !== 0 || this.pendingTaskActions.length !== 0;
    }

    //Taken from type checker
    private static resolveDirectProvidesDecls(ttype: NominalTypeSignature): NominalTypeSignature[] {
        const tnmapping = TemplateNameMapper.generateTemplateMappingForTypeDecl(ttype);
        const pdecls: NominalTypeSignature[] = [];
        for(let i = 0; i < ttype.decl.provides.length; ++i) {
            const ptype = ttype.decl.provides[i];
            if(!(ptype instanceof NominalTypeSignature) || !(ptype.decl instanceof AbstractConceptTypeDecl)) {
                continue;
            }

            if(ptype.decl.terms.length !== ptype.alltermargs.length) {
                continue;
            }

            const ptmapping = TemplateNameMapper.generateTemplateMappingForTypeDecl(ptype);
            const fullmapping = TemplateNameMapper.merge(tnmapping, ptmapping);
            pdecls.push(ptype.remapTemplateBindings(fullmapping) as NominalTypeSignature);
        }

        return pdecls;
    }

    //Taken from type checker
    private static resolveTypeMethodImplementation(tsig: NominalTypeSignature, name: string, isTemplate: boolean, hasLambda: boolean, pkinds: ("ref" | "out" | "out?" | "inout")[]): [NominalTypeSignature, MethodDecl] | undefined {
        const mmsig = {name: name, isTemplate: isTemplate, hasLambda: hasLambda, pkinds: pkinds};
        const cci = (tsig as NominalTypeSignature).decl.methods.find((c) => Assembly.resolveSigMatch(mmsig, {name: c.name, isTemplate: c.terms.length !== 0, hasLambda: c.params.some((p) => p.type instanceof LambdaTypeSignature), pkinds: [c.isThisRef ? "ref" : undefined, ...c.params.map((p) => p.pkind)].filter((pk) => pk !== undefined) as ("ref" | "out" | "out?" | "inout")[]}));

        if(cci !== undefined && !cci.attributes.some((attr) => attr.name === "abstract")) {
            return [tsig, cci];
        }
        else {
            const provides = Monomorphizer.resolveDirectProvidesDecls(tsig);
            for(let i = 0; i < provides.length; ++i) {
                const flookup = this.resolveTypeMethodImplementation(provides[i], name, isTemplate, hasLambda, pkinds);
                if(flookup !== undefined) {
                    return flookup;
                }
            }

            return undefined;
        }
    }

    private loadNewPendingVCalls(): {mkey: string, mdecl: TypeSignature, mimpl: MethodDecl, tterms: TypeSignature[], lambdas: { pname: string, psigkey: string }[], prepostikey: string}[] {
        let npends: {mkey: string, mdecl: TypeSignature, mimpl: MethodDecl, tterms: TypeSignature[], lambdas: { pname: string, psigkey: string }[], prepostikey: string}[] = [];

        for(let i = 0; i < this.instantiatedVMethodCalls.length; ++i) {
            const vcall = this.instantiatedVMethodCalls[i];

            const possibleinsts = this.instantiatedVTypeDefs.filter((ivtd) => ivtd.vsupers.some((vs) => vs.tkeystr === vcall.enclosingType.tkeystr));
            for(let j = 0; j < possibleinsts.length; ++j) {
                const pkinds = vcall.mdecl.params.map((p) => p.pkind).filter((k) => k !== undefined) as ("ref" | "out" | "out?" | "inout")[];
                const [tinst, minst] = Monomorphizer.resolveTypeMethodImplementation(possibleinsts[j].tsig as NominalTypeSignature, vcall.mdecl.name, vcall.mdecl.terms.length !== 0, vcall.mdecl.params.some((p) => p.type instanceof LambdaTypeSignature), pkinds) as [TypeSignature, MethodDecl];

                const mkey = computeInvokeKeyForTypeMethod(tinst, minst, vcall.terms, vcall.lambdas);
                if(!this.isAlreadySeenMemberMethod(mkey) && !npends.some((npe) => npe.mkey === mkey)) {
                    npends.push({ mkey: mkey, mdecl: tinst, mimpl: minst, tterms: vcall.terms, lambdas: vcall.lambdas, prepostikey: "" });
                }
            }
        }

        //
        //TODO: from copilot -- Dispatch only considers already-instantiated concrete types, but subtype discovery currently skips generic concepts. With a non-public Foo provides Bar<Int> and a public main(v: Bar<Int>) that only calls v.foo(), Foo is never instantiated, leaving an empty dispatcher and no parsable Foo input. Discover applicable concrete implementations of instantiated generic concepts before finalizing dispatch.
        //

        return npends;
    }

    private static loadWellKnownType(assembly: Assembly, name: string, wellknownTypes: Map<string, TypeSignature>) {
        const ccore = assembly.getCoreNamespace();

        const tdecl = ccore.typedecls.find((td) => td.name === name);
        assert(tdecl !== undefined, "Failed to find well known type");

        wellknownTypes.set(name, new NominalTypeSignature(tdecl.sinfo, undefined, tdecl, []));
    }

    static computeInstantiations(assembly: Assembly, istesting: boolean, roonts: string[]): NamespaceInstantiationInfo[] {
        let wellknownTypes = new Map<string, TypeSignature>();
        wellknownTypes.set("Void", new VoidTypeSignature(SourceInfo.implicitSourceInfo()));

        Monomorphizer.loadWellKnownType(assembly, "None", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "Some", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "Bool", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "Int", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "Nat", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "ChkInt", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "ChkNat", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "Rational", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "Float", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "Decimal", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "DecimalDegree", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "LatLongCoordinate", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "Complex", wellknownTypes);

        Monomorphizer.loadWellKnownType(assembly, "CChar", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "UnicodeChar", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "Byte", wellknownTypes);

        Monomorphizer.loadWellKnownType(assembly, "String", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "CString", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "ByteBuffer", wellknownTypes);

        Monomorphizer.loadWellKnownType(assembly, "Regex", wellknownTypes);
        Monomorphizer.loadWellKnownType(assembly, "CRegex", wellknownTypes);

        let iim = new Monomorphizer(assembly, wellknownTypes);
        iim.instantiateTypeSignature(iim.getWellKnownType("None"), undefined);
        iim.instantiateTypeSignature(iim.getWellKnownType("Bool"), undefined);

        if(!istesting) {
            for(let i = 0; i < roonts.length; ++i) {
                const ns = assembly.getToplevelNamespace(roonts[i]) as NamespaceDeclaration;
                iim.instantiateRootNamespaceDeclaration(ns);
            }
        }
        else {
            for(let i = 0; i < roonts.length; ++i) {
                const ns = assembly.getToplevelNamespace(roonts[i]) as NamespaceDeclaration;
                iim.instantiateRootNamespaceDeclarationForTest(ns);
            }
        }

        let newvcalls = true;
        while(newvcalls) {
            while(iim.hasPendingWork()) {
                if(iim.pendingNominalTypeDecls.length !== 0) {
                    const ntd = iim.pendingNominalTypeDecls[0];
                    const ns = assembly.resolveNamespaceDecl(ntd.type.ns.ns) as NamespaceDeclaration;
                    if(ntd.type instanceof TaskDecl) {
                        iim.instantiateTaskDecl(ns, ntd.type, ntd);
                    }
                    else {
                        iim.instantiateNamespaceTypeDecl(ns, ntd);
                    }

                    iim.completedInstantiations.add(ntd.tkey);
                    iim.pendingNominalTypeDecls.shift();
                }
                else {
                    if(iim.pendingNamespaceFunctions.length !== 0) {
                        const nfd = iim.pendingNamespaceFunctions[0];
                        iim.instantiateNamespaceFunctionDecl(nfd.namespace, nfd);

                        iim.completedNamespaceFunctions.add(nfd.fkey);
                        iim.pendingNamespaceFunctions.shift();
                    }
                    else if(iim.pendingTypeFunctions.length !== 0) {
                        const tfd = iim.pendingTypeFunctions[0];
                        iim.instantiateTypeFunctionDecl((tfd.type as NominalTypeSignature).decl, tfd);

                        iim.completedTypeFunctions.add(tfd.fkey);
                        iim.pendingTypeFunctions.shift();
                    }
                    else if(iim.pendingAgentsAndAPIs.length !== 0) {
                        const paa = iim.pendingAgentsAndAPIs[0];
                        if(paa.aainvkoke instanceof AgentDecl) {
                            iim.instantiateAgentDecl(paa.namespace, paa);
                        }
                        else {
                            iim.instantiateAPIDecl(paa.namespace, paa);
                        }

                        iim.completedAgentsAndAPIs.add(paa.fkey);
                        iim.pendingAgentsAndAPIs.shift();
                    }
                    else if(iim.pendingTypeMethods.length !== 0) {
                        const tmd = iim.pendingTypeMethods[0];
                        iim.instantiateMethodDecl((tmd.type as NominalTypeSignature).decl, tmd);

                        iim.completedMemberMethods.add(tmd.mkey);
                        iim.pendingTypeMethods.shift();
                    }
                    else if(iim.pendingTaskActions.length !== 0) {
                        const tmd = iim.pendingTaskActions[0];
                        iim.instantiateTaskActionDecl((tmd.type as NominalTypeSignature).decl, tmd);
                    
                        iim.completedTaskActions.add(tmd.mkey);
                        iim.pendingTaskActions.shift();
                    }
                    else {
                        assert(false, "Unknown element to instantiate")
                    }
                }
            }

            const nncalls = iim.loadNewPendingVCalls();
            newvcalls = nncalls.length !== 0;

            for(let i = 0; i < nncalls.length; i++) {
                iim.instantiateSpecificResolvedMemberMethod(nncalls[i].mdecl, nncalls[i].mimpl, nncalls[i].tterms, nncalls[i].lambdas, nncalls[i].prepostikey);
            }
        }

        //finalize the vcall options for abstract or virtual declarations
        for(let i = 0; i < iim.instantiatedVMethodCalls.length; ++i) {
            const vcall = iim.instantiatedVMethodCalls[i];
            const nsinst = iim.instantiation.find((nsi) => nsi.ns.emit() === (vcall.enclosingType as NominalTypeSignature).decl.ns.emit()) as NamespaceInstantiationInfo;

            const possibleinsts = iim.instantiatedVTypeDefs.filter((ivtd) => ivtd.vsupers.some((vs) => vs.tkeystr === vcall.enclosingType.tkeystr));
            let vvopts: VCallOptEntry[] = [];
            for(let j = 0; j < possibleinsts.length; ++j) {
                const pkinds = vcall.mdecl.params.map((p) => p.pkind).filter((k) => k !== undefined) as ("ref" | "out" | "out?" | "inout")[];
                const [tinst, minst] = Monomorphizer.resolveTypeMethodImplementation(possibleinsts[j].tsig as NominalTypeSignature, vcall.mdecl.name, vcall.mdecl.terms.length !== 0, vcall.mdecl.params.some((p) => p.type instanceof LambdaTypeSignature), pkinds) as [TypeSignature, MethodDecl];

                const mkey = computeInvokeKeyForTypeMethod(tinst, minst, vcall.terms, vcall.lambdas);

                const typeMapping = TemplateNameMapper.generateTemplateMappingForTypeDecl(tinst as NominalTypeSignature);
                const methodMapping = TemplateNameMapper.createInitialMapping(new Map<string, TypeSignature>(minst.terms.map((term, ti) => [term.name, vcall.terms[ti]])));
                const mmapping = TemplateNameMapper.merge(typeMapping, methodMapping);
                const restype = minst.resultType.remapTemplateBindings(mmapping);

                vvopts.push(new VCallOptEntry(mkey, possibleinsts[j].tsig, restype));
            }

            nsinst.vcallopts.push({ tkey: vcall.enclosingType.tkeystr, vkey: vcall.ikey, ikeys: vvopts });
        }

        return iim.instantiation;
    }

    static computeExecutableInstantiations(assembly: Assembly, roonts: string[]): NamespaceInstantiationInfo[] {
        return Monomorphizer.computeInstantiations(assembly, false, roonts);
    }

    static computeTestInstantiations(assembly: Assembly, roonts: string[]): NamespaceInstantiationInfo[] {
        return Monomorphizer.computeInstantiations(assembly, true, roonts);
    }
}

export { 
    Monomorphizer
};