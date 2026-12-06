
import { SourceInfo } from "../../frontend/build_decls.js";
import { DashResultTypeSignature, EListTypeSignature, FormatPathTypeSignature, FormatStringTypeSignature, FullyQualifiedNamespace, LambdaParameterSignature, LambdaTypeSignature, NominalTypeSignature, RecursiveAnnotation, TemplateNameMapper, TemplateTypeSignature, TypeSignature, VoidTypeSignature } from "../../frontend/type.js";
import { AbortStatement, AbstractBodyImplementation, AccessEnumExpression, AccessEnvValueExpression, AccessNamespaceConstantExpression, AccessStaticFieldExpression, AccessVariableExpression, AgentInvokeExpression, APIInvokeExpression, ArgumentList, AssertStatement, BaseRValueExpression, BinAddExpression, BinDivExpression, BinKeyEqExpression, BinKeyNeqExpression, BinMultExpression, BinSubExpression, BlockStatement, BodyImplementation, BuiltinBodyImplementation, CallNamespaceFunctionExpression, CallRefInvokeExpression, CallRefSelfExpression, CallRefThisExpression, CallRefVariableExpression, CallTaskActionExpression, CallTypeFunctionExpression, ChkLogicBaseExpression, ChkLogicExpression, ChkLogicExpressionTag, ChkLogicImpliesExpression, ConditionalValueExpression, ConstructorEListExpression, ConstructorLambdaExpression, ConstructorPrimaryExpression, DebugStatement, DispatchPatternStatement, DispatchTaskStatement, EmptyStatement, Expression, ExpressionBodyImplementation, ExpressionTag, FormatStringArgComponent, FormatStringTextComponent, HoleBodyImplementation, HoleStatement, IfElifElseStatement, IfElseStatement, IfStatement, InterpolateFormatExpression, ITest, ITestBinderGuard, ITestFail, ITestGuard, ITestGuardSet, ITestNone, ITestOk, ITestSimpleGuard, ITestSome, ITestType, ITestTypeGuard, KeyCompareEqExpression, KeyCompareLessExpression, LambdaInvokeExpression, LiteralCStringExpression, LiteralFormatCStringExpression, LiteralFormatStringExpression, LiteralRegexExpression, LiteralSimpleExpression, LiteralStringExpression, LiteralTypedCStringExpression, LiteralTypeDeclValueExpression, LiteralTypedFormatCStringExpression, LiteralTypedFormatStringExpression, LiteralTypedStringExpression, LogicAndExpression, LogicOrExpression, MapEntryConstructorExpression, MatchStatement, NumericEqExpression, NumericGreaterEqExpression, NumericGreaterExpression, NumericLessEqExpression, NumericLessExpression, NumericNeqExpression, PassingArgumentValue, PositionalArgumentValue, PostfixAccessFromIndex, PostfixAccessFromName, PostfixAsConvert, PostfixAssignFields, PostfixInvoke, PostfixIsTest, PostfixOp, PostfixOpTag, PostfixProjectFromNames, PostfixSliceOperator, PrefixNegateOrPlusOpExpression, PrefixNotOpExpression, ReturnMultiStatement, ReturnSingleStatement, ReturnVoidStatement, RValueExpression, RValueExpressionTag, SelfUpdateStatement, SpecialConstructorExpression, SpreadArgumentValue, StandardBodyImplementation, Statement, StatementTag, StdArgumentValue, SwitchStatement, TaskAccessInfoExpression, TaskAllExpression, TaskCheckAndHandleTerminationStatement, TaskDashExpression, TaskMultiExpression, TaskRaceExpression, TaskRunExpression, TaskStatusStatement, TaskYieldStatement, ThisUpdateStatement, UpdateStatement, VariableAssignmentStatement, VariableDeclarationStatement, VariableInitializationStatement, VariableMultiAssignmentStatement, VariableMultiDeclarationStatement, VariableMultiInitializationStatement, VarUpdateStatement, VoidRefCallStatement } from "../../frontend/body.js";
import { AbstractCollectionTypeDecl, AbstractConceptTypeDecl, AbstractEntityTypeDecl, AbstractNominalTypeDecl, AdditionalTypeDeclTag, AgentDecl, APIDecl, APIDeniedTypeDecl, APIErrorTypeDecl, APIDroppedTypeDecl, APIRejectedTypeDecl, APIResultTypeDecl, APISuccessTypeDecl, Assembly, ConceptTypeDecl, ConstMemberDecl, ConstructableTypeDecl, DatatypeMemberEntityTypeDecl, DatatypeTypeDecl, DeclarationAttibute, EntityTypeDecl, EnumTypeDecl, EnvironmentVariableInformation, EventListTypeDecl, FailTypeDecl, InvariantDecl, InvokeParameterDecl, ListTypeDecl, MapEntryTypeDecl, MapTypeDecl, MemberFieldDecl, MethodDecl, NamespaceConstDecl, NamespaceDeclaration, NamespaceFunctionDecl, OkTypeDecl, OptionTypeDecl, PostConditionDecl, PreConditionDecl, PrimitiveEntityTypeDecl, QueueTypeDecl, ResourceInformation, ResultTypeDecl, SetTypeDecl, SomeTypeDecl, StackTypeDecl, TaskActionDecl, TaskConfiguration, TaskDecl, TestAssociation, TypedeclTypeDecl, TypeFunctionDecl, ValidateDecl } from "../../frontend/assembly.js";

import { IRDashResultTypeSignature, IREListTypeSignature, IRFormatCStringTypeSignature, IRFormatPathFragmentTypeSignature, IRFormatPathGlobTypeSignature, IRFormatPathTypeSignature, IRFormatStringTypeSignature, IRFormatTypeSignature, IRLambdaParameterPackTypeSignature, IRNominalTypeSignature, IRTypeSignature, IRVoidTypeSignature } from "../irdefs/irtype.js";
import { IRDateRepresentation, IRDeltaDateRepresentation, IRDeltaTimeRepresentation, IRLiteralChkIntExpression, IRLiteralChkNatExpression, IRLiteralBoolExpression, IRLiteralByteBufferExpression, IRLiteralByteExpression, IRLiteralCCharExpression, IRLiteralComplexExpression, IRLiteralCRegexExpression, IRLiteralCStringExpression, IRLiteralDecimalExpression, IRLiteralDeltaDateTimeExpression, IRLiteralDeltaISOTimeStampExpression, IRLiteralDeltaLogicalTimeExpression, IRLiteralDeltaSecondsExpression, IRLiteralFloatExpression, IRLiteralIntExpression, IRLiteralISOTimeStampExpression, IRLiteralLatLongCoordinateExpression, IRLiteralLogicalTimeExpression, IRLiteralNatExpression, IRLiteralNoneExpression, IRLiteralPlainDateExpression, IRLiteralPlainTimeExpression, IRLiteralRationalExpression, IRLiteralSHAContentHashExpression, IRLiteralStringExpression, IRLiteralTAITimeExpression, IRLiteralTZDateTimeExpression, IRLiteralUnicodeCharExpression, IRLiteralUnicodeRegexExpression, IRLiteralUUIDv4Expression, IRLiteralUUIDv7Expression, IRStatement, IRTimeRepresentation, IRLiteralFormatStringExpression, IRFormatStringTextComponent, IRFormatStringArgComponent, IRFormatStringComponent, IRLiteralFormatCStringExpression, IRLiteralTypedExpression, IRLiteralExpression, IRTypeDeclInvariantCheckStatement, IRLiteralTypedStringExpression, IRLiteralTypedCStringExpression, IRTaskAccessIDExpression, IRTaskAccessParentIDExpression, IRAccessEnvHasExpression, IRAccessEnvGetExpression, IRAccessEnvTryGetExpression, IRAccessConstantExpression, IRAccessEnumExpression, IRSimpleExpression, IRPreconditionCheckStatement, IRExpression, IRTempAssignExpressionStatement, IRAccessTempVariableExpression, IRAccessLocalVariableExpression, IRAccessCapturedVariableExpression, IRAccessParameterVariableExpression, IRPrefixNotOpExpression, IRAccessTypeDeclValueExpression, IRConstructSafeTypeDeclExpression, IRPrefixNegateOpExpression, IRBinAddExpression, IRErrorAdditionBoundsCheckStatement, IRBinSubExpression, IRBinMultExpression, IRBinDivExpression, IRErrorDivisionByZeroCheckStatement, IRErrorSubtractionBoundsCheckStatement, IRErrorMultiplicationBoundsCheckStatement, IRNumericEqExpression, IRNumericNeqExpression, IRNumericLessExpression, IRNumericLessEqExpression, IRNumericGreaterExpression, IRNumericGreaterEqExpression, IRLogicAndExpression, IRLogicOrExpression, IRNopStatement, IRVariableDeclarationStatement, IRVariableInitializationStatement, IRReturnVoidSimpleStatement, IRAbortStatement, IRImmediateExpression, IRReturnValueSimpleStatement, IRChkLogicImpliesShortCircuitStatement, IRInvokeDirectExpression, IRLogicSimpleConditionalExpression, IRLogicConditionalStatement, IRVariableInitializationDirectInvokeStatement, IRInvokeSimpleExpression, IRInvokeImplicitsExpression, IRTempAssignStdInvokeStatement, IRTempAssignRefInvokeStatement, IRReturnDirectInvokeStatement, IRReturnDirectInvokeImplicitsStatement, IRAssertStatement, IRDebugStatement, IRBody, IRBuiltinBody, IRHoleBody, IRStandardBody, IRBinKeyEqDirectExpression, IRBinKeyLessDirectExpression, IRIsNoneOptionExpression, IRIsNotNoneOptionExpression, IRIsOptionEqValueExpression, IRIsOptionNeqValueExpression, IRIsSomeEqValueExpression, IRIsSomeNeqValueExpression, IRBinKeyNeqDirectExpression, IRConstructorOkTypeExpression, IRConstructorFailTypeExpression, IRConstructorSomeTypeExpression, IRConstructorMapEntryTypeExpression, IRLiteralDecimalDegreeExpression, IRTypeDeclSizeRangeCheckCStringStatement, IRTypeDeclSizeRangeCheckUnicodeStringStatement, IRTypeDeclFormatCheckCStringStatement, IRTypeDeclFormatCheckUnicodeStringStatement, IRLiteralOptionOfNoneExpression, IRConvertConceptRepresentationExpression, IRConstructResultFromOkExpression, IRConstructOptionFromSomeExpression, IRConstructResultFromFailExpression, IRBoxEntityToConceptRepresentationExpression, IRSimpleIfStatement, IRBlockStatement, IRSimpleIfElseStatement, IRConstructorStandardEntityExpression, IREntityInvariantCheckStatement, IRConstructExpression, IRVariableInitializationDirectConstructorStatement, IRReturnDirectConstructStatement, IRVariableAssignmentStatement, IRVariableAssignmentDirectInvokeStatement, IRVariableAssignmentDirectConstructorStatement, IRConstructorListEmptyExpression, IRConstructorListSingletonsExpression, IRReturnDirectConstructWithBoxStatement, IRVariableInitializationDirectInvokeWithImplicitStatement, IRVariableAssignmentDirectInvokeWithImplicitStatement, IRInvokeSimpleWithImplicitsExpression, IRVoidInvokeStatement, IRVariableInitializationDirectConstructorWithBoxStatement, IRVariableAssignmentDirectConstructorWithBoxStatement, IRInterpolateFormatStringExpression, IRInterpolateFormatCStringExpression, IRAccessFieldSpecialExpression, IRAccessFieldDirectExpression, IRAccessFieldVirtualExpression, IRStaticIsTypeSubtypeOfExpression, IRIsConceptRepresentationOfTypeExpression, IRIsNotConceptRepresentationOfTypeExpression, IRIsNotConceptRepresentationSubtypeOfTypeExpression, IRIsConceptRepresentationSubtypeOfTypeExpression, IRExtractSomeFromOptionExpression, IRExtractSomeValueFromOptionExpression, IRErrorTypeAssertionCheckStatement, IRUnboxEntityFromConceptRepresentationExpression, IRConstructorLambdaExpression, IRMatchExactStatement, IRMatchGeneralStatement, IRErrorExhaustiveStatement, IRPostconditionCheckStatement, IRTypeDeclNumericRangeCheckStatement, IRTempAssignDirectConstructorStatement, IRConstructorEListExpression, IRAccessEListIndexExpression, IRConstructorMapEmptyExpression, IRConstructorMapSingletonsExpression, IRUpdateParamDirectStatement, IRUpdateLocalDirectStatement, IRAbstractBody, IRInvokeCallAgentOrAPIExpression, IRConstructorAPISuccessTypeExpression, IRConstructorListPassthroughExpression, IRConstructorListMixedExpression, IRInvokeTaskActionExpression, IRImplicitInvokeArgPassKind, IRConstructorGenerateDefaultFieldStatement, IRAtomicStatement, IRInvokeExpression, IRTempAssignStatement, IRConstructorSetEmptyExpression, IRConstructorSetSingletonsExpression, IRTempAssignMultiStepStatement } from "../irdefs/irbody.js";
import { IRCRegex, IRURegex, IRSourceInfo, IRCodeFileInfo } from "../irdefs/irsupport.js";
import { IRAgentDecl, IRAPIDecl, IRAPIDeniedTypeDecl, IRAPIErrorTypeDecl, IRAPIDroppedTypeDecl, IRAPIRejectedTypeDecl, IRAPIResultTypeDecl, IRAPISuccessTypeDecl, IRAssembly, IRConceptTypeDecl, IRConstantDecl, IRDatatypeMemberEntityTypeDecl, IRDatatypeTypeDecl, IRDeclarationDocString, IRDeclarationMetaTag, IREntityTypeDecl, IREnumTypeDecl, IREnvironmentVariableInformation, IREventListTypeDecl, IRExampleDecl, IRFailTypeDecl, IRInvariantDecl, IRInvokeDecl, IRInvokeParameterDecl, IRLambdaParameterPackDecl, IRListTypeDecl, IRMapEntryTypeDecl, IRMapTypeDecl, IRMemberFieldDecl, IROkTypeDecl, IROptionTypeDecl, IRPostConditionDecl, IRPreConditionDecl, IRPrimitiveEntityTypeDecl, IRQueueTypeDecl, IRResourceInformation, IRResultTypeDecl, IRSetTypeDecl, IRSomeTypeDecl, IRStackTypeDecl, IRTaskActionDecl, IRTaskConfiguration, IRTaskDecl, IRTestAssociation, IRTestDecl, IRTypedeclCStringTypeDecl, IRTypedeclStringTypeDecl, IRTypedeclSimpleTypeDecl, IRTypedeclBoundedTypeDecl, IRValidateDecl, IRVInvokeInfo } from "../irdefs/irassembly.js";

import { InvokeInstantiationInfo, LambdaInstantiationInfo, NamespaceInstantiationInfo, TypeInstantiationInfo } from "./instantiations.js";
import { getBSQIRForm, getCPPForm, getSMTForm } from "@bosque/jsbrex";

import assert from "node:assert";

class ASMToIRConverter {
    readonly assembly: Assembly;

    readonly generateTestInfo: boolean;
    readonly testfilefilter: string[] | undefined;
    readonly testfilters: TestAssociation[] | undefined;

    cregexs: Map<string, IRCRegex>;
    uregexs: Map<string, IRURegex>;
    elists: IREListTypeSignature[];
    dashtypes: IRDashResultTypeSignature[];
    formats: IRFormatTypeSignature[];
    lpacks: IRLambdaParameterPackTypeSignature[];

    formatcstrings: IRLiteralFormatCStringExpression[] = [];
    formatstrings: IRLiteralFormatStringExpression[] = [];

    errInfos: { file: string, sinfo: IRSourceInfo, kind: "arith" | "runtime" | "userspec", checkID: number }[];
    errCtr: number;

    currentFile: string | undefined;

    isTaskAllowed: boolean = false;
    currentReturnType: TypeSignature | undefined;
    currentImplicitReturnVar: string | undefined;
    
    currentNamespaceInstantiation: NamespaceInstantiationInfo | undefined;
    currentTypeInstantiation: TypeInstantiationInfo | undefined;
    currentInvokeInstantation: InvokeInstantiationInfo | undefined;
    currentLambdaInstantiation: LambdaInstantiationInfo | undefined;

    currentBinds: TemplateNameMapper | undefined;
    currentLambdaConsMap: Map<number, string> | undefined;
    currentMonoInvIdMap: Map<number, [string, string]> | undefined;

    pendingblocks: IRStatement[][];
    rescopeStack: Map<string, string>[]; //Maps from old name to new name
    tmpVarCtr: number;

    constructor(assembly: Assembly, generateTestInfo: boolean, testfilefilter: string[] | undefined, testfilters: TestAssociation[] | undefined) {
        this.assembly = assembly;
        this.generateTestInfo = generateTestInfo;
        this.testfilefilter = testfilefilter;
        this.testfilters = testfilters;

        this.cregexs = new Map<string, IRCRegex>();
        this.uregexs = new Map<string, IRURegex>();
        this.elists = [];
        this.dashtypes = [];
        this.formats = [];
        this.lpacks = [];

        this.errInfos = [];
        this.errCtr = 0;

        this.pendingblocks = [];
        this.rescopeStack = [];
        this.tmpVarCtr = 0;
    }

    private initCodeTypeProcessingContext(file: string, isTaskAllowed: boolean, typeinst: TypeInstantiationInfo) {
        this.currentFile = file;
        this.isTaskAllowed = isTaskAllowed;
        this.currentReturnType = undefined;
        this.currentImplicitReturnVar = undefined;

        this.currentTypeInstantiation = typeinst;
        this.currentInvokeInstantation = undefined;
        this.currentLambdaInstantiation = undefined;

        this.currentBinds = typeinst.binds;
        this.currentLambdaConsMap = typeinst.lambdacons;
        this.currentMonoInvIdMap = typeinst.monoinvids;

        this.pendingblocks = [];
        this.rescopeStack = [];
        this.tmpVarCtr = 0;
    }

    private initCodeInvokeProcessingContext(file: string, isTaskAllowed: boolean, rtype: TypeSignature, implicitreturn: InvokeParameterDecl | undefined, invokeinst: InvokeInstantiationInfo) {
        this.currentFile = file;
        this.isTaskAllowed = isTaskAllowed;
        this.currentImplicitReturnVar = implicitreturn !== undefined ? implicitreturn.name : undefined;

        this.currentTypeInstantiation = undefined;
        this.currentInvokeInstantation = invokeinst;
        this.currentLambdaInstantiation = undefined;

        this.currentBinds = invokeinst.binds;
        this.currentLambdaConsMap = invokeinst.lambdacons;
        this.currentMonoInvIdMap = invokeinst.monoinvids;

        this.pendingblocks = [];
        this.rescopeStack = [];
        this.tmpVarCtr = 0;

        this.currentReturnType = this.tproc(rtype);
    }

    private initCodeLambdaProcessingContext(file: string, rtype: TypeSignature, implicitreturn: LambdaParameterSignature | undefined, lambdainst: LambdaInstantiationInfo) {
        this.currentFile = file;
        this.isTaskAllowed = false;
        this.currentImplicitReturnVar = implicitreturn !== undefined ? implicitreturn.name : undefined;

        this.currentTypeInstantiation = undefined;
        this.currentInvokeInstantation = undefined;
        this.currentLambdaInstantiation = lambdainst;

        this.currentBinds = lambdainst.binds;
        this.currentLambdaConsMap = lambdainst.lambdacons;
        this.currentMonoInvIdMap = lambdainst.monoinvids;

        this.pendingblocks = [];
        this.rescopeStack = [];
        this.tmpVarCtr = 0;

        this.currentReturnType = this.tproc(rtype);
    }

    private extendProcessingContextForExpEval(rtype: TypeSignature) {
        this.currentReturnType = rtype;
    }

    private convertSourceInfo(sinfo: SourceInfo): IRSourceInfo {
        return new IRSourceInfo(sinfo.line, sinfo.column);
    }

    private registerError(file: string, sinfo: IRSourceInfo, kind: "arith" | "runtime" | "userspec"): number {
        this.errInfos.push({ file: file, sinfo: sinfo, kind: kind, checkID: this.errCtr });
        return this.errCtr++;
    }

    private generateLocalTemplateMapping(tnames: string[], terms: TypeSignature[]): TemplateNameMapper | undefined {
        assert(terms.length === tnames.length);

        if(terms.length === 0) {
            return undefined;
        }

        let tmap = new Map<string, TypeSignature>();
        tnames.forEach((t, ii) => {
            tmap.set(t, terms[ii]);
        });

        return TemplateNameMapper.createInitialMapping(tmap);
    }

    private applyLocalTemplateMapping(tsig: TypeSignature, mapper: TemplateNameMapper | undefined): TypeSignature {
        return mapper !== undefined ? tsig.remapTemplateBindings(mapper) : tsig;
    }

    private generateTempVarName(): number {
        return this.tmpVarCtr++;
    }

    private processLocalVariableName(vname: string): string {
        for(let i = this.rescopeStack.length - 1; i >= 0; --i) {
            const rescopeMap = this.rescopeStack[i];
            if(rescopeMap.has(vname)) {
                return rescopeMap.get(vname) as string;
            }
        }

        return vname;
    }

    private pushStatementBlock() {
        this.pendingblocks.push([]);
    }

    private popStatementBlock(): IRStatement[] {
        const bb = this.pendingblocks.pop() as IRStatement[];

        const abortidx = bb.findIndex((stmt) => stmt instanceof IRAbortStatement);
        if(abortidx === -1 || abortidx < bb.length - 1) {
            return bb;
        }
        else {
            return bb.slice(0, abortidx + 1);
        }
    }

    private pushStatement(stmt: IRStatement) {
        return this.pendingblocks[this.pendingblocks.length - 1].push(stmt);
    }

    private pushStatements(stmts: IRStatement[]) {
        return this.pendingblocks[this.pendingblocks.length - 1].push(...stmts);
    }

    private static extractLiteralDateInfo(datestr: string): IRDateRepresentation {
        const y = parseInt(datestr.slice(0, 4), 10);
        const m = parseInt(datestr.slice(5, 7), 10);
        const d = parseInt(datestr.slice(8, 10), 10);

        return new IRDateRepresentation(y, m, d);
    }

    private static extractLiteralTimeInfo(timestr: string): IRTimeRepresentation {
        const h = parseInt(timestr.slice(0, 2), 10);
        const m = parseInt(timestr.slice(3, 5), 10);
        const s = parseInt(timestr.slice(6, 8), 10);
        
        return new IRTimeRepresentation(h, m, s);
    }

    private static extractLiteralDeltaDateInfo(datestr: string): IRDeltaDateRepresentation {
        const pa = datestr.split("-");
        const y = parseInt(pa[0], 10);
        const m = parseInt(pa[1], 10);
        const d = parseInt(pa[2], 10);

        return new IRDeltaDateRepresentation(y, m, d);
    }

    private static extractLiteralDeltaTimeInfo(datestr: string): IRDeltaTimeRepresentation {
        const pa = datestr.split(":");
        const h = parseInt(pa[0], 10);
        const m = parseInt(pa[1], 10);
        const s = parseInt(pa[2], 10);

        return new IRDeltaTimeRepresentation(h, m, s);
    }

    private processCRegex(inns: FullyQualifiedNamespace, regexstr: string): IRCRegex {
        const fullre = getBSQIRForm(regexstr, inns.emit());

        if(this.cregexs.has(fullre)) {
            return this.cregexs.get(fullre) as IRCRegex;
        }
        else {
            const smtre = getSMTForm(regexstr, inns.emit());
            const cppre = getCPPForm(regexstr, inns.emit());
            
            const rectr = this.cregexs.size;
            const inst: IRCRegex = new IRCRegex(rectr, fullre, smtre, cppre);
            this.cregexs.set(fullre, inst);
        
            return inst;
        }
    }

    private processURegex(inns: FullyQualifiedNamespace, regexstr: string): IRURegex {
        const fullre = getBSQIRForm(regexstr, inns.emit());

        if(this.uregexs.has(fullre)) {
            return this.uregexs.get(fullre) as IRURegex;
        }
        else {
            const smtre = getSMTForm(regexstr, inns.emit());
            const cppre = getCPPForm(regexstr, inns.emit());

            const rectr = this.uregexs.size;
            const inst: IRURegex = new IRURegex(rectr, fullre, smtre, cppre);
            this.uregexs.set(fullre, inst);

            return inst;
        }
    }

    private processStringBytes(sval: string): number[] {
        let cpoints: number[] = [];
        
        let pos = 0;
        while(pos < sval.length) {
            const cc = sval.codePointAt(pos) as number;
            cpoints.push(cc);
            pos += cc > 0xffff ? 2 : 1;
        }

        return cpoints;
    }

    private tproc(ttype: TypeSignature): TypeSignature {
        return this.currentBinds !== undefined ? ttype.remapTemplateBindings(this.currentBinds) : ttype;
    }

    private processTypeSignature(tsig: TypeSignature): IRTypeSignature {
        let rtsig: TypeSignature = this.tproc(tsig);

        if(rtsig instanceof VoidTypeSignature) {
            return new IRVoidTypeSignature();
        }
        else if(rtsig instanceof NominalTypeSignature) {
            return new IRNominalTypeSignature(rtsig.tkeystr);
        }
        else if(rtsig instanceof EListTypeSignature) {
            const elisttsig = rtsig as EListTypeSignature;
            const irents = elisttsig.entries.map<IRTypeSignature>((ent) => this.processTypeSignature(ent));

            if(this.elists.find((el) => el.tkeystr === rtsig.tkeystr) === undefined) {
                this.elists.push(new IREListTypeSignature(rtsig.tkeystr, irents));
            }

            return new IREListTypeSignature(rtsig.tkeystr, irents);
        }
        else if(rtsig instanceof DashResultTypeSignature) {
            const drtsig = rtsig as DashResultTypeSignature;
            const irents = drtsig.entries.map<IRTypeSignature>((ent) => this.processTypeSignature(ent));

            if(this.dashtypes.find((el) => el.tkeystr === rtsig.tkeystr) === undefined) {
                this.dashtypes.push(new IRDashResultTypeSignature(rtsig.tkeystr, irents));
            }

            return new IRDashResultTypeSignature(rtsig.tkeystr, irents);
        }
        else if(rtsig instanceof FormatStringTypeSignature) {
            const ffmtsig = rtsig as FormatStringTypeSignature;
            const irfmts = ffmtsig.terms.map<{argname: string, argtype: IRTypeSignature}>((term) => {
                return {argname: term.argname, argtype: this.processTypeSignature(term.argtype)};
            });

            let fsig: IRFormatTypeSignature;
            if(ffmtsig.oftype === "CString") {
                fsig = new IRFormatCStringTypeSignature(rtsig.tkeystr, this.processTypeSignature(ffmtsig.rtype), irfmts);
            }
            else {
                fsig = new IRFormatStringTypeSignature(rtsig.tkeystr, this.processTypeSignature(ffmtsig.rtype), irfmts);
            }

            if(this.formats.find((el) => el.tkeystr === rtsig.tkeystr) === undefined) {
                this.formats.push(fsig);
            }
            return fsig;
        }
        else if(rtsig instanceof FormatPathTypeSignature) {
            const fpathtsig = rtsig as FormatPathTypeSignature;
            const irfmts = fpathtsig.terms.map<{argname: string, argtype: IRTypeSignature}>((term) => {
                return {argname: term.argname, argtype: this.processTypeSignature(term.argtype)};
            });

            let fsig: IRFormatTypeSignature;
            if(fpathtsig.oftype === "Path") {
                fsig = new IRFormatPathTypeSignature(rtsig.tkeystr, this.processTypeSignature(fpathtsig.rtype), irfmts);
            }
            else if(fpathtsig.oftype === "PathFragment") {
                fsig = new IRFormatPathFragmentTypeSignature(rtsig.tkeystr, this.processTypeSignature(fpathtsig.rtype), irfmts);
            }
            else {
                fsig = new IRFormatPathGlobTypeSignature(rtsig.tkeystr, this.processTypeSignature(fpathtsig.rtype), irfmts);
            }

            if(this.formats.find((el) => el.tkeystr === rtsig.tkeystr) === undefined) {
                this.formats.push(fsig);
            }
            return fsig;
        }
        else {
            assert(false, `ASMToIRConverter: Unsupported type signature -- ${rtsig.tkeystr}`);
        }
    }

    //If we flatten an expression but it is nested then we need to simplify it -- this handles that by creating temps!
    private makeExpressionSimple(exp: IRExpression, oftype: TypeSignature): IRSimpleExpression {
        if(exp instanceof IRSimpleExpression) {
            return exp;
        }
        else {
            const irtype = this.processTypeSignature(oftype);
            const tmpname = this.generateTempVarName();

            if(exp instanceof IRInvokeSimpleExpression) {
                this.pushStatement(new IRTempAssignStdInvokeStatement(tmpname, irtype, exp));
            }
            else if(exp instanceof IRInvokeImplicitsExpression) {
                this.pushStatement(new IRTempAssignRefInvokeStatement(tmpname, irtype, exp.ivar, exp.ivartype, exp.passkind, exp));
            }
            else if(exp instanceof IRConstructExpression) {
                this.pushStatement(new IRTempAssignDirectConstructorStatement(tmpname, irtype, exp));
            }
            else {
                this.pushStatement(new IRTempAssignExpressionStatement(tmpname, irtype, exp));
            }

            return new IRAccessTempVariableExpression(tmpname);
        }
    }

    //If we flatten an expression but it is nested then we need to simplify it -- this handles that by creating temps!
    private makeExpressionImmediate(exp: IRExpression, oftype: TypeSignature): IRImmediateExpression {
        if(exp instanceof IRImmediateExpression) {
            return exp;
        }
        else {
            const sexp = this.makeExpressionSimple(exp, oftype);

            const irtype = this.processTypeSignature(oftype);
            const tmpname = this.generateTempVarName();
            this.pushStatement(new IRTempAssignExpressionStatement(tmpname, irtype, sexp));

            return new IRAccessTempVariableExpression(tmpname);
        }
    }

    private coerceToBoolForTest(exp: IRSimpleExpression, oftype: TypeSignature): IRSimpleExpression {
        if(oftype.tkeystr === "Bool") {
            return exp;
        }
        else {
            //TODO: check if this is a literal typedecl true/false and optimize

            return new IRAccessTypeDeclValueExpression(this.processTypeSignature(oftype), exp);
        }
    }

    private makeCoercionExplicitAsNeeded(exp: IRSimpleExpression, fromtype: TypeSignature, totype: TypeSignature): IRSimpleExpression {
        const ftype = this.tproc(fromtype);
        const ttype = this.tproc(totype);

        if(ftype.tkeystr === ttype.tkeystr) {
            return exp;
        }
        else {
            assert(ftype instanceof NominalTypeSignature, `ASMToIRConverter::makeCoercionExplicitAsNeeded - fromtype (${ftype.tkeystr}) not nominal`);
            assert(ttype instanceof NominalTypeSignature, `ASMToIRConverter::makeCoercionExplicitAsNeeded - totype (${ttype.tkeystr}) not nominal`);

            if(ftype.decl instanceof AbstractConceptTypeDecl) {
                return new IRConvertConceptRepresentationExpression(this.processTypeSignature(ftype), this.processTypeSignature(ttype), exp);
            }
            else {
                if(ftype.tkeystr === "None") {
                    return new IRLiteralOptionOfNoneExpression(this.processTypeSignature(ttype));
                }
                else if(ftype.decl instanceof SomeTypeDecl) {
                    return new IRConstructOptionFromSomeExpression(this.processTypeSignature(ttype), this.processTypeSignature(ftype), exp);
                }
                else if(ftype.decl instanceof OkTypeDecl) {
                    return new IRConstructResultFromOkExpression(this.processTypeSignature(ttype), this.processTypeSignature(ftype), exp);
                }
                else if(ftype.decl instanceof FailTypeDecl) {
                    return new IRConstructResultFromFailExpression(this.processTypeSignature(ttype), this.processTypeSignature(ftype), exp);
                }
                else {
                    return new IRBoxEntityToConceptRepresentationExpression(this.processTypeSignature(ttype), this.processTypeSignature(ftype), exp);
                }
            }
        }
    }

    private convertPassingKind(pkind: "ref" | "out" | "out?" | "inout"): IRImplicitInvokeArgPassKind {
        switch(pkind) {
            case "ref": {
                return IRImplicitInvokeArgPassKind.Ref;
            }
            case "out": {
                return IRImplicitInvokeArgPassKind.Out;
            }
            case "out?": {
                return IRImplicitInvokeArgPassKind.OutCond;
            }
            case "inout": {
                return IRImplicitInvokeArgPassKind.InOut;
            }
            default: assert(false, `Unknown passing kind -- ${pkind}`);
        }
    }

    private static isLiteralFalseExpression(exp: IRExpression): boolean {
        //TODO: can make this work with literal typedecls too
        return exp instanceof IRLiteralBoolExpression && exp.value === false;
    }

    private static isLiteralTrueExpression(exp: IRExpression): boolean {
        //TODO: can make this work with literal typedecls too
        return exp instanceof IRLiteralBoolExpression && exp.value === true;
    }

    private getSpecialType(tname: string): IRTypeSignature {
        return new IRNominalTypeSignature(tname);
    }

    private processITestCond_None(src: TypeSignature, sexp: IRSimpleExpression, isnot: boolean, makeimm: boolean): [IRSimpleExpression, IRImmediateExpression | undefined] {
        const srctype = src as NominalTypeSignature;

        //!none === some
        if(isnot) {
            //if srctype is none or Some<...> then we can constant fold, otherwise we need to generate a test
            if(srctype.decl instanceof AbstractEntityTypeDecl) {
                return [new IRLiteralBoolExpression(srctype.tkeystr !== "None"), undefined];
            }
            else {
                const iexp = makeimm ? this.makeExpressionImmediate(sexp, srctype) : sexp;
                return [new IRIsNotNoneOptionExpression(iexp, this.processTypeSignature(srctype)), makeimm ? iexp : undefined];
            }
        }
        else {
            //if srctype is none then we can constant fold, if it is Some<...> then we can constant fold, otherwise we need to generate a test
            if(srctype.decl instanceof AbstractEntityTypeDecl) {
                return [new IRLiteralBoolExpression(srctype.tkeystr === "None"), undefined];
            }
            else {
                const iexp = makeimm ? this.makeExpressionImmediate(sexp, srctype) : sexp;
                return [new IRIsNoneOptionExpression(iexp, this.processTypeSignature(srctype)), makeimm ? iexp : undefined];
            }
        }
    }

    private processITestCond_Some(src: TypeSignature, sexp: IRSimpleExpression, isnot: boolean, makeimm: boolean): [IRSimpleExpression, IRImmediateExpression | undefined] {
        const srctype = src as NominalTypeSignature;

        //!some === none
        if(isnot) {
            //if srctype is none or Some<...> then we can constant fold, otherwise we need to generate a test
            if(srctype.decl instanceof AbstractEntityTypeDecl) {
                return [new IRLiteralBoolExpression(srctype.tkeystr === "None"), undefined];
            }
            else {
                const iexp = makeimm ? this.makeExpressionImmediate(sexp, srctype) : sexp;
                return [new IRIsNoneOptionExpression(iexp, this.processTypeSignature(srctype)), makeimm ? iexp : undefined];
            }
        }
        else {
            //if srctype is none then we can constant fold, if it is Some<...> then we can constant fold, otherwise we need to generate a test
            if(srctype.decl instanceof AbstractEntityTypeDecl) {
                return [new IRLiteralBoolExpression(srctype.tkeystr !== "None"), undefined];
            }
            else {
                const iexp = makeimm ? this.makeExpressionImmediate(sexp, srctype) : sexp;
                return [new IRIsNotNoneOptionExpression(iexp, this.processTypeSignature(srctype)), makeimm ? iexp : undefined];
            }
        }
    }

    private processITestCond_Ok(src: TypeSignature, sexp: IRSimpleExpression, isnot: boolean, makeimm: boolean): [IRSimpleExpression, IRImmediateExpression | undefined] {
        //!ok === fail
        /*
        if(isnot) {
            const rinfo = this.relations.splitOnErr(src, this.constraints);
            if(rinfo === undefined) {
                this.reportError(src.sinfo, `Unable to err-split type ${src.emit()}`);
                return { bindtrue: undefined, bindfalse: undefined };
            }
            else {
                return { bindtrue: rinfo.overlapErrE, bindfalse: rinfo.remainOkT };
            }
        }
        else {
            const rinfo = this.relations.splitOnOk(src, this.constraints);
            if(rinfo === undefined) {
                this.reportError(src.sinfo, `Unable to nothing-split type ${src.emit()}`);
                return { bindtrue: undefined, bindfalse: undefined };
            }
            else {
                return { bindtrue: rinfo.overlapOkT, bindfalse: rinfo.remainErrE };
            }
        }
        */
       assert(false, "Not implemented yet -- flatten ok/fail");
    }

    private processITestCond_Fail(src: TypeSignature, sexp: IRSimpleExpression, isnot: boolean, makeimm: boolean): [IRSimpleExpression, IRImmediateExpression | undefined] {
        //!fail === ok
        /*
        if(isnot) {
            const rinfo = this.relations.splitOnOk(src, this.constraints);
            if(rinfo === undefined) {
                this.reportError(src.sinfo, `Unable to err-split type ${src.emit()}`);
                return { bindtrue: undefined, bindfalse: undefined };
            }
            else {
                return { bindtrue: rinfo.overlapOkT, bindfalse: rinfo.remainErrE };
            }
        }
        else {
            const rinfo = this.relations.splitOnErr(src, this.constraints);
            if(rinfo === undefined) {
                this.reportError(src.sinfo, `Unable to nothing-split type ${src.emit()}`);
                return { bindtrue: undefined, bindfalse: undefined };
            }
            else {
                return { bindtrue: rinfo.overlapErrE, bindfalse: rinfo.remainOkT };
            }
        }
        */
       assert(false, "Not implemented yet -- flatten ok/fail");
    }

    private processITestCond_Type(src: TypeSignature, sexp: IRSimpleExpression, oftype: TypeSignature, isnot: boolean, makeimm: boolean): [IRSimpleExpression, IRImmediateExpression | undefined] {
        if(oftype.tkeystr === "None") {
            return this.processITestCond_None(src, sexp, isnot, makeimm);
        }
        else if((oftype instanceof NominalTypeSignature) && (oftype.decl instanceof SomeTypeDecl)) {
            return this.processITestCond_Some(src, sexp, isnot, makeimm);
        }
        else if((oftype instanceof NominalTypeSignature) && (oftype.decl instanceof OkTypeDecl)) {
            return this.processITestCond_Ok(src, sexp, isnot, makeimm);
        }
        else if((oftype instanceof NominalTypeSignature) && (oftype.decl instanceof FailTypeDecl)) {
            return this.processITestCond_Fail(src, sexp, isnot, makeimm);
        }
        else if((src instanceof NominalTypeSignature) && (src.tkeystr === "None" || (src.decl instanceof SomeTypeDecl)) && (oftype instanceof NominalTypeSignature) && (oftype.decl instanceof OptionTypeDecl)) {
            const isoptsubtype = src.tkeystr === "None" || ((src instanceof NominalTypeSignature) && (src.decl instanceof SomeTypeDecl)) || src.tkeystr === oftype.tkeystr;

            if(isnot) {
                return [new IRLiteralBoolExpression(!isoptsubtype), undefined];
            }
            else {
                return [new IRLiteralBoolExpression(isoptsubtype), undefined];
            }
        }
        else if((oftype instanceof NominalTypeSignature) && (oftype.decl instanceof ResultTypeDecl)) {
            assert(false, "Not implemented yet -- flatten option/result");
        }
        else if((oftype instanceof NominalTypeSignature) && (oftype.decl instanceof APISuccessTypeDecl)) {
            assert(false, "Not implemented yet -- flatten api success");
        }
        else if((oftype instanceof NominalTypeSignature) && (oftype.decl instanceof APIResultTypeDecl)) {
            assert(false, "Not implemented yet -- flatten api result");
        }
        else {
            if(!(oftype instanceof NominalTypeSignature)) {
                //then this is is the special typesig types case and just depends on the names
                const aresame = (this.tproc(src).tkeystr === this.tproc(oftype).tkeystr);
                return [new IRLiteralBoolExpression(isnot ? !aresame : aresame), undefined];
            }
            else if(!(src instanceof NominalTypeSignature)) {
                //then this is is the special typesig types case -- special typesigs can never be of concept types!
                return [new IRLiteralBoolExpression(isnot), undefined];
            }
            else {
                if(oftype.decl instanceof AbstractEntityTypeDecl) {
                    //oftype is conrete entity

                    if(src.decl instanceof AbstractEntityTypeDecl) {
                        //then just depends on the names at compile time
                        const aresame = (this.tproc(src).tkeystr === this.tproc(oftype).tkeystr);
                        return [new IRLiteralBoolExpression(isnot ? !aresame : aresame), undefined];
                    }
                    else {
                        //Handle concrete oftype and abstract arg
                        const iexp = makeimm ? this.makeExpressionImmediate(sexp, src) : sexp;
                        if(isnot) {
                            // Handle negation of type test for non-abstract concept types
                            return [new IRIsNotConceptRepresentationOfTypeExpression(iexp, this.processTypeSignature(src), this.processTypeSignature(oftype)), makeimm ? iexp : undefined];
                        }
                        else {
                            // Handle type test for non-abstract concept types
                            return [new IRIsConceptRepresentationOfTypeExpression(iexp, this.processTypeSignature(src), this.processTypeSignature(oftype)), makeimm ? iexp : undefined];
                        }
                    }
                }
                else {
                    //oftype is concept
                    if(src.decl instanceof AbstractEntityTypeDecl) {
                        //emit subtype test but it is static since we know the concrete type at compile time
                        return [new IRStaticIsTypeSubtypeOfExpression(this.processTypeSignature(src), this.processTypeSignature(oftype), isnot), undefined];
                    }
                    else {
                        //handle abstract oftype and abstract arg
                        const iexp = makeimm ? this.makeExpressionImmediate(sexp, src) : sexp;
                        if(isnot) {
                            // Handle negation of type test for abstract concept types
                            return [new IRIsNotConceptRepresentationSubtypeOfTypeExpression(iexp, this.processTypeSignature(src), this.processTypeSignature(oftype)), makeimm ? iexp : undefined];
                        }
                        else {
                            // Handle type test for abstract concept types
                            return [new IRIsConceptRepresentationSubtypeOfTypeExpression(iexp, this.processTypeSignature(src), this.processTypeSignature(oftype)), makeimm ? iexp : undefined];
                        }
                    }
                }
            }
        }
    }
    
    private processITestAsBoolean(src: TypeSignature, sexp: IRSimpleExpression, tt: ITest): IRSimpleExpression {
        let ops: [IRSimpleExpression, IRSimpleExpression | undefined];

        if(tt instanceof ITestType) {
            ops = this.processITestCond_Type(src, sexp, this.tproc(tt.ttype), tt.isnot, false);
        }
        else {
            if(tt instanceof ITestNone) {
                ops = this.processITestCond_None(src, sexp, tt.isnot, false);
            }
            else if(tt instanceof ITestSome) {
                ops = this.processITestCond_Some(src, sexp, tt.isnot, false);
            }
            else if(tt instanceof ITestOk) {
                ops = this.processITestCond_Ok(src, sexp, tt.isnot, false);
            }
            else {
                assert(tt instanceof ITestFail, "missing case in ITest");
                ops = this.processITestCond_Fail(src, sexp, tt.isnot, false);
            }
        }

        return ops[0];
    }

    private processITestConvert_SafeNone(src: TypeSignature, sexp: IRSimpleExpression, isunwrap: boolean): IRSimpleExpression {
        //if srctype is none then just return none (in any case)
        return new IRLiteralNoneExpression();
    }

    private processITestConvert_SafeSome(src: TypeSignature, sexp: IRSimpleExpression, isunwrap: boolean): IRSimpleExpression {
        const srctype = src as NominalTypeSignature;

        if(srctype.decl instanceof AbstractEntityTypeDecl) {
            if(!isunwrap) {
                //src must be Some and we are not unwrapping so just return it
                return sexp;
            }
            else {
                //need to get value ot of some
                const sometype = this.processTypeSignature(srctype);
                const oftype = this.processTypeSignature(srctype.alltermargs[0]);

                return new IRAccessFieldSpecialExpression(sometype, sexp, sometype, "value", oftype);
            }
        }
        else {
            const opttype = this.processTypeSignature(srctype);
            const oftype = this.processTypeSignature(srctype.alltermargs[0]);
            const sometype = new IRNominalTypeSignature(`Some<${oftype.tkeystr}>`);

            return isunwrap ? new IRExtractSomeValueFromOptionExpression(opttype, sometype, oftype, sexp) : new IRExtractSomeFromOptionExpression(opttype, sometype, sexp);
        }
    }

    private processITestConvert_SafeOk(src: TypeSignature, sexp: IRSimpleExpression, isunwrap: boolean): IRSimpleExpression {
       assert(false, "Not implemented yet -- flatten ok/fail");
    }

    private processITestConvert_SafeFail(src: TypeSignature, sexp: IRSimpleExpression, isunwrap: boolean): IRSimpleExpression {
       assert(false, "Not implemented yet -- flatten ok/fail");
    }

    private processITestConvert_SafeType(src: TypeSignature, sexp: IRSimpleExpression, trgttype: TypeSignature): IRSimpleExpression {
        if(trgttype.tkeystr === "None") {
            return this.processITestConvert_SafeNone(src, sexp, false);
        }
        else if((trgttype instanceof NominalTypeSignature) && (trgttype.decl instanceof SomeTypeDecl)) {
            return this.processITestConvert_SafeSome(src, sexp, false);
        }
        else if((trgttype instanceof NominalTypeSignature) && (trgttype.decl instanceof OkTypeDecl)) {
            return this.processITestConvert_SafeOk(src, sexp, false);
        }
        else if((trgttype instanceof NominalTypeSignature) && (trgttype.decl instanceof FailTypeDecl)) {
            return this.processITestConvert_SafeFail(src, sexp, false);
        }
        else if((trgttype instanceof NominalTypeSignature) && (trgttype.decl instanceof OptionTypeDecl)) {
            if(src.tkeystr === "None") {
                return new IRLiteralOptionOfNoneExpression(this.processTypeSignature(trgttype));
            }
            else if((src instanceof NominalTypeSignature) && (src.decl instanceof SomeTypeDecl)) {
                return new IRConstructOptionFromSomeExpression(this.processTypeSignature(trgttype), this.processTypeSignature(src), sexp);
            }
            else {
                return sexp; //both option<T>
            }
        }
        else if((trgttype instanceof NominalTypeSignature) && (trgttype.decl instanceof ResultTypeDecl)) {
            assert(false, "Not implemented yet -- flatten option/result");
        }
        else if((trgttype instanceof NominalTypeSignature) && (trgttype.decl instanceof APISuccessTypeDecl)) {
            assert(false, "Not implemented yet -- flatten api success");
        }
        else if((trgttype instanceof NominalTypeSignature) && (trgttype.decl instanceof APIResultTypeDecl)) {
            assert(false, "Not implemented yet -- flatten api result");
        }
        else {
            if(!(trgttype instanceof NominalTypeSignature)) {
                assert(this.tproc(src).tkeystr === this.tproc(trgttype).tkeystr, "these can never be subtypes so only option is if types are same so just return -- something went wrong");
                return sexp;
            }
            else {
                if(trgttype.decl instanceof AbstractEntityTypeDecl) {
                    if(this.tproc(src).tkeystr === this.tproc(trgttype).tkeystr) {
                        return sexp;
                    }
                    else {
                        assert((src instanceof NominalTypeSignature) && (src.decl instanceof AbstractConceptTypeDecl), "otherwise the test would always be false (and this fails)");
                        return new IRUnboxEntityFromConceptRepresentationExpression(this.processTypeSignature(src), this.processTypeSignature(trgttype), sexp);
                    }
                }
                else {
                    //trgttype is concept
                    if((src as NominalTypeSignature).decl instanceof AbstractEntityTypeDecl) {
                        return new IRBoxEntityToConceptRepresentationExpression(this.processTypeSignature(trgttype), this.processTypeSignature(src), sexp);
                    }
                    else {
                        //both concepts so see which way to convert
                        if(this.tproc(src).tkeystr === this.tproc(trgttype).tkeystr) {
                           return sexp;
                        }
                        else {
                            return new IRConvertConceptRepresentationExpression(this.processTypeSignature(src), this.processTypeSignature(trgttype), sexp);
                        }
                    }
                }
            }
        }
    }

    private processITestAsConvertFlow(src: TypeSignature, sexp: IRSimpleExpression, tt: ITest, followpathtypett: TypeSignature | undefined, followpathtypeff: TypeSignature | undefined): [IRSimpleExpression | undefined, IRSimpleExpression | undefined] {
        if(tt instanceof ITestType) {
            return [
                followpathtypett !== undefined ? this.processITestConvert_SafeType(src, sexp, followpathtypett) : undefined, 
                followpathtypeff !== undefined ? this.processITestConvert_SafeType(src, sexp, followpathtypeff) : undefined
            ];
        }
        else {
            if(tt instanceof ITestNone) {
                if(tt.isnot) {
                    return [
                        followpathtypett !== undefined ? this.processITestConvert_SafeSome(src, sexp, true) : undefined,
                        followpathtypeff !== undefined ? this.processITestConvert_SafeNone(src, sexp, true) : undefined
                    ];
                }
                else {
                    return [
                        followpathtypett !== undefined ? this.processITestConvert_SafeNone(src, sexp, true) : undefined,
                        followpathtypeff !== undefined ? this.processITestConvert_SafeSome(src, sexp, true) : undefined
                    ];
                }
            }
            else if(tt instanceof ITestSome) {
                if(tt.isnot) {
                    return [
                        followpathtypett !== undefined ? this.processITestConvert_SafeNone(src, sexp, true) : undefined,
                        followpathtypeff !== undefined ? this.processITestConvert_SafeSome(src, sexp, true) : undefined
                    ];
                }
                else {
                    return [
                        followpathtypett !== undefined ? this.processITestConvert_SafeSome(src, sexp, true) : undefined,
                        followpathtypeff !== undefined ? this.processITestConvert_SafeNone(src, sexp, true) : undefined
                    ];
                }
            }
            else if(tt instanceof ITestOk) {
                if(tt.isnot) {
                    return [
                        followpathtypett !== undefined ? this.processITestConvert_SafeFail(src, sexp, true) : undefined,
                        followpathtypeff !== undefined ? this.processITestConvert_SafeOk(src, sexp, true) : undefined
                    ];
                }
                else {
                    return [
                        followpathtypett !== undefined ? this.processITestConvert_SafeOk(src, sexp, true) : undefined,
                        followpathtypeff !== undefined ? this.processITestConvert_SafeFail(src, sexp, true) : undefined
                    ];
                }
            }
            else {
                assert(tt instanceof ITestFail, "missing case in ITest");

                if(tt.isnot) {
                    return [
                        followpathtypett !== undefined ? this.processITestConvert_SafeOk(src, sexp, true) : undefined,
                        followpathtypeff !== undefined ? this.processITestConvert_SafeFail(src, sexp, true) : undefined
                    ];
                }
                else {
                    return [
                        followpathtypett !== undefined ? this.processITestConvert_SafeFail(src, sexp, true) : undefined,
                        followpathtypeff !== undefined ? this.processITestConvert_SafeOk(src, sexp, true) : undefined
                    ];
                }
            }
        }
    }

    private flattenITestGuardExpression(exp: Expression): IRSimpleExpression {
        switch (exp.tag) {
            case ExpressionTag.CallRefVariableExpression: {
                const crexp = exp as CallRefVariableExpression;

                return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenCallRefVariableExpression(crexp), this.tproc(crexp.getType())), this.tproc(crexp.getType()));
            }
            case ExpressionTag.CallRefThisExpression: {
                const crexp = exp as CallRefThisExpression;
                
                return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenCallRefThisExpression(crexp), this.tproc(crexp.getType())), this.tproc(crexp.getType()));
            }
            case ExpressionTag.CallRefSelfExpression: {
                const crexp = exp as CallRefSelfExpression;

                return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenCallRefSelfExpression(crexp), this.tproc(crexp.getType())), this.tproc(crexp.getType()));
            }
            case ExpressionTag.CallTaskActionExpression: {
                const crexp = exp as CallTaskActionExpression;
                
                return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenCallTaskActionExpression(crexp), this.tproc(crexp.getType())), this.tproc(crexp.getType()));
            }
            default: {
                const ttag = exp.tag;

                if(ttag === ExpressionTag.CallNamespaceFunctionExpression) {
                    const crexp = exp as CallNamespaceFunctionExpression;

                    return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenCallNamespaceFunctionExpression(crexp), this.tproc(crexp.getType())), this.tproc(crexp.getType()));
                }
                else if(ttag === ExpressionTag.CallTypeFunctionExpression) {
                    const crexp = exp as CallTypeFunctionExpression;

                    return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenCallTypeFunctionExpression(crexp), this.tproc(crexp.getType())), this.tproc(crexp.getType()));
                }
                else if(ttag === ExpressionTag.LambdaInvokeExpression) {
                    const crexp = exp as LambdaInvokeExpression;

                    return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenLambdaInvokeExpression(crexp), this.tproc(crexp.getType())), this.tproc(crexp.getType()));
                }
                else if(ttag === ExpressionTag.PostfixOpExpression) {
                    const crexp = exp as PostfixOp;

                    return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenPostfixOp(crexp), this.tproc(crexp.getType())), this.tproc(crexp.getType()));
                }
                else if(ttag === ExpressionTag.PrefixNotOpExpression) {
                    const nexp = exp as PrefixNotOpExpression;
                    const nval = this.coerceToBoolForTest(this.flattenITestGuardExpression(nexp.exp), this.tproc(nexp.exp.getType()));

                    if(ASMToIRConverter.isLiteralTrueExpression(nval)) {
                        return new IRLiteralBoolExpression(false);
                    }
                    else if(ASMToIRConverter.isLiteralFalseExpression(nval)) {
                        return new IRLiteralBoolExpression(true);
                    }
                    else {
                        return new IRPrefixNotOpExpression(nval, this.getSpecialType("Bool"));
                    }
                }
                else if(ttag === ExpressionTag.LogicAndExpression) {
                    const aexps = (exp as LogicAndExpression).exps.map((e) => this.coerceToBoolForTest(this.flattenITestGuardExpression(e), this.tproc(e.getType())));
                    
                    const mustfalse = aexps.some((aexp) => ASMToIRConverter.isLiteralFalseExpression(aexp));
                    if(mustfalse) {
                        return new IRLiteralBoolExpression(false);
                    }
                    else {
                        const filteredexps = aexps.filter((aexp) => !ASMToIRConverter.isLiteralTrueExpression(aexp));
                        if(filteredexps.length === 0) {
                            return new IRLiteralBoolExpression(true);
                        }
                        else if(filteredexps.length === 1) {
                            return filteredexps[0];
                        }
                        else {
                            return new IRLogicAndExpression(filteredexps);
                        }
                    }
                }
                else {
                    return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenExpression(exp), this.tproc(exp.getType())), this.tproc(exp.getType()));
                }
            }
        }
    }

    private flattenITestGuard(sinfo: SourceInfo, tt: ITestGuard, gidx: number): [IRSimpleExpression, { ee: IRSimpleExpression, srctype: TypeSignature, itest: ITest } | undefined] {
        if(tt instanceof ITestSimpleGuard) {
            return [this.flattenITestGuardExpression(tt.exp), undefined];
        }
        else if(tt instanceof ITestTypeGuard) {
            const texp = this.flattenExpression(tt.exp);
            const sexp = this.makeExpressionSimple(texp, tt.exp.getType());

            return [this.processITestAsBoolean(tt.exp.getType(), sexp, tt.itest), { ee: sexp, srctype: tt.exp.getType(), itest: tt.itest }];
        }
        else if(tt instanceof ITestBinderGuard) {
            const texp = this.flattenExpression(tt.exp);
            const iexp = this.makeExpressionImmediate(texp, tt.exp.getType());

            return [this.processITestAsBoolean(tt.exp.getType(), iexp, tt.itest), { ee: iexp, srctype: tt.exp.getType(), itest: tt.itest }];
        }
        else {
            assert(false, "Unknown ITestGuard type"); //TODO check and do binders here!!!
        }
    }

    private flattenITestGuardSet(sinfo: SourceInfo, tt: ITestGuardSet): [IRSimpleExpression, { ee: IRSimpleExpression, srctype: TypeSignature, itest: ITest }[]] {
        const grenvs = tt.guards.map((guard, ii) => this.flattenITestGuard(sinfo, guard, ii));
        const iebinds = grenvs.map((ginfo) => ginfo[1]).filter((gbi) => gbi !== undefined) as { ee: IRSimpleExpression, srctype: TypeSignature, itest: ITest }[];

        const mustfalse = grenvs.some((aexp) => ASMToIRConverter.isLiteralFalseExpression(aexp[0]));
        if(mustfalse) {
            return [new IRLiteralBoolExpression(false), iebinds];
        }
        else {
            const filteredexps = grenvs.filter((aexp) => !ASMToIRConverter.isLiteralTrueExpression(aexp[0]));
            if(filteredexps.length === 0) {
                return [new IRLiteralBoolExpression(true), iebinds];
            }
            else if(filteredexps.length === 1) {
                return [filteredexps[0][0], iebinds];
            }
            else {
                return [new IRLogicAndExpression(filteredexps.map((fe) => fe[0])), iebinds];
            }
        }
    }

    private flattenInvokeArgs(haspreconds: boolean, haspostconds: boolean, shuffleinfo: [number, TypeSignature][], params: InvokeParameterDecl[], args: ArgumentList, resttype: TypeSignature | undefined, restinfo: [number, boolean, TypeSignature][] | undefined, imapper: TemplateNameMapper | undefined): IRSimpleExpression[] {
        const aargs: IRSimpleExpression[] = [];

        for(let i = 0; i < shuffleinfo.length; ++i) {
            const ii = shuffleinfo[i];
            const pinfo = params[i];
            const ftype = this.applyLocalTemplateMapping(pinfo.type, imapper);
            
            if(ii[0] === -1) {
                const crexp = this.assembly.tryReduceConstantExpression(pinfo.optDefaultValue as Expression, imapper);

                if(crexp !== undefined) {
                    const sexp = this.flattenExpression(crexp);
                    const cexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, crexp.getType()), crexp.getType(), ftype);

                    const fexp = (haspreconds || haspostconds) ? this.makeExpressionImmediate(cexp, ftype) : cexp;
                    aargs.push(fexp);
                }
                else {
                    assert(false, "ASMToIRConverter::flattenCallExpression - Invoke computation for default argument not implemented");
                }
            }
            else {
                const eexp = args.args[ii[0]] as StdArgumentValue;
                const sexp = this.flattenExpression(eexp.exp);
                const cexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, eexp.exp.getType()), eexp.exp.getType(), ftype);

                const fexp = (haspreconds || haspostconds) ? this.makeExpressionImmediate(cexp, ftype) : cexp;
                aargs.push(fexp);
            }
        }

        //do rest parameter as needed
        if(resttype !== undefined) {
            const rrtype = this.applyLocalTemplateMapping(resttype, imapper);
            const rrinfo = restinfo as [number, boolean, TypeSignature][];

            let clexp: IRConstructExpression;
            if(rrinfo.length === 0) {
                if((rrtype as NominalTypeSignature).decl instanceof ListTypeDecl) {
                    clexp = new IRConstructorListEmptyExpression(this.processTypeSignature(rrtype));
                }
                else {                    
                    assert(false, "ASMToIRConverter::flattenCallExpression - Invoke computation for rest arguments with empty non-list type not implemented");
                }
            }
            else if(rrinfo.every((rri) => !rri[1])) {
                const clist = rrinfo.map((rri) => {
                    const eexp = args.args[rri[0]] as StdArgumentValue;
                    const sexp = this.flattenExpression(eexp.exp);
                    return this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, eexp.exp.getType()), eexp.exp.getType(), rrinfo[0][2]);
                }); 

                if((rrtype as NominalTypeSignature).decl instanceof ListTypeDecl) {
                    clexp = new IRConstructorListSingletonsExpression(this.processTypeSignature(rrtype), clist);
                }
                else {
                    assert(false, "ASMToIRConverter::flattenCallExpression - Invoke computation for rest arguments with non-list type not implemented");
                }
            }
            else {
                assert(false, "ASMToIRConverter::flattenCallExpression - Invoke computation for rest arguments with spread not implemented");
            }

            const tvname = this.generateTempVarName();
            this.pushStatement(new IRTempAssignDirectConstructorStatement(tvname, this.processTypeSignature(rrtype), clexp));
            aargs.push(new IRAccessTempVariableExpression(tvname));
        }

        return aargs;
    }

    private flattenCallNamespaceFunctionExpression(exp: CallNamespaceFunctionExpression): IRExpression {
        const fdecl = exp.resolvedFunction as NamespaceFunctionDecl;

        const haspreconds = fdecl.preconditions.length > 0;
        const haspostconds = fdecl.postconditions.length > 0;
        const [iname, _] = (this.currentMonoInvIdMap as Map<number, [string, string]>).get(exp.monoinvid as number) as [string, string];

        const imapper = this.generateLocalTemplateMapping(fdecl.terms.map((t) => t.name), exp.terms);
        const aargs = this.flattenInvokeArgs(haspreconds, haspostconds, exp.shuffleinfo, fdecl.params, exp.args, exp.resttype, exp.restinfo, imapper);

        //do preconditions as needed
        for(let i = 0; i < fdecl.preconditions.length; ++i) {
            const invdecl = fdecl.preconditions[i];
            this.pushStatement(new IRPreconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, aargs));
        } 

        if(!exp.args.hasSpecialRef()) {
            if(!haspostconds) {
                return new IRInvokeSimpleExpression(iname, aargs);
            }
            else {
                const tmpres = this.generateTempVarName();
                this.pushStatement(new IRTempAssignStdInvokeStatement(tmpres, this.processTypeSignature(exp.getType()), new IRInvokeSimpleExpression(iname, aargs)));

                //do postconditions as needed
                const postargs = [new IRAccessTempVariableExpression(tmpres), ...aargs]
                for(let i = 0; i < fdecl.postconditions.length; ++i) {
                    const invdecl = fdecl.postconditions[i];
                    this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, postargs));
                } 

                return new IRAccessTempVariableExpression(tmpres);
            }
        }
        else {
            const srpos = exp.shuffleinfo.findIndex((si) => exp.args.args[si[0]] instanceof PassingArgumentValue);
            const ii = exp.shuffleinfo[srpos][0];
            const passarg = exp.args.args[ii] as PassingArgumentValue;
            const ivar = (passarg.exp as AccessVariableExpression).srcname;
            const ivartype = this.processTypeSignature((passarg.exp as AccessVariableExpression).getType());
            
           if(!haspostconds) {
                return new IRInvokeSimpleWithImplicitsExpression(iname, aargs, ii, ivar, ivartype, this.convertPassingKind(passarg.kind));
            }
            else {
                let tmppass: number | undefined = undefined;
                if(passarg.kind !== "out" && passarg.kind !== "out?") {
                    tmppass = this.generateTempVarName();
                    this.pushStatement(new IRTempAssignExpressionStatement(tmppass, ivartype, aargs[srpos]));
                }

                const tmpres = this.generateTempVarName();
                this.pushStatement(new IRTempAssignRefInvokeStatement(tmpres, this.processTypeSignature(exp.getType()), ivar, ivartype, this.convertPassingKind(passarg.kind), new IRInvokeSimpleWithImplicitsExpression(iname, aargs, ii, ivar, ivartype, this.convertPassingKind(passarg.kind))));
            
                //do postconditions as needed
                let postargs = [new IRAccessTempVariableExpression(tmpres), ...aargs];
                if(tmppass !== undefined) {
                    postargs = [new IRAccessTempVariableExpression(tmpres), new IRAccessTempVariableExpression(tmppass), ...postargs];
                }

                for(let i = 0; i < fdecl.postconditions.length; ++i) {
                    const invdecl = fdecl.postconditions[i];
                    this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, postargs));
                } 

                return new IRAccessTempVariableExpression(tmpres);
            }
        }
    }

    private flattenCallTypeFunctionSpecialExpressionMeld(exp: CallTypeFunctionExpression): IRExpression {
        const [iname, _] = (this.currentMonoInvIdMap as Map<number, [string, string]>).get(exp.monoinvid as number) as [string, string];

        const argtype = this.tproc(exp.ttype);
        const v1 = this.makeExpressionSimple(this.flattenExpression((exp.args.args[0] as StdArgumentValue).exp), argtype);
        const v2 = this.makeExpressionSimple(this.flattenExpression((exp.args.args[1] as StdArgumentValue).exp), argtype);

        return new IRInvokeSimpleExpression(iname, [v1, v2]);
    }

    private flattenCallTypeFunctionSpecialExpressionTFrom(exp: CallTypeFunctionExpression): IRExpression {
        //currently only allowed special call is "T::from" for constructing a typedecl -- just need to emit that (see flattenSpecialTypeDeclConstructor)

        const ctype = this.tproc(exp.getType()) as NominalTypeSignature;
        const tdecl = ctype.decl as TypedeclTypeDecl;

        const cargt = this.tproc((exp.args.args[0] as StdArgumentValue).exp.getType());
        let cval = this.makeExpressionSimple(this.flattenExpression((exp.args.args[0] as StdArgumentValue).exp), cargt);
        
        if(tdecl.allInvariants.length !== 0 || tdecl.optofexp !== undefined || tdecl.optsizerng !== undefined) {
            cval = this.makeExpressionImmediate(cval, tdecl.valuetype);
        }

        if(tdecl.optsizerng !== undefined) {
            const mmin = tdecl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.min), tdecl.valuetype), tdecl.valuetype) : undefined;
            const mmax = tdecl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.max), tdecl.valuetype), tdecl.valuetype) : undefined;

            if(tdecl.valuetype.tkeystr === "CString") {
                this.pushStatement(new IRTypeDeclSizeRangeCheckCStringStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), mmin, mmax, cval as IRImmediateExpression));
            }
            else if(tdecl.valuetype.tkeystr === "String") {
                this.pushStatement(new IRTypeDeclSizeRangeCheckUnicodeStringStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), mmin, mmax, cval as IRImmediateExpression));
            }
            else {
                this.pushStatement(new IRTypeDeclNumericRangeCheckStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), mmin, mmax, cval as IRImmediateExpression));
            }
        }

        if(tdecl.optofexp !== undefined) {
            if(tdecl.valuetype.tkeystr === "CString") {
                const regex = this.flattenExpression(tdecl.optofexp) as IRLiteralCRegexExpression;
                this.pushStatement(new IRTypeDeclFormatCheckCStringStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), cval as IRImmediateExpression, regex));
            }
            else {
                const regex = this.flattenExpression(tdecl.optofexp) as IRLiteralUnicodeRegexExpression;
                this.pushStatement(new IRTypeDeclFormatCheckUnicodeStringStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), cval as IRImmediateExpression, regex));
            }
        }

        if(tdecl.allInvariants.length !== 0) {
            const invchecks = tdecl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, cval);
            });
                
            this.pushStatements(invchecks);
        }

        return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(ctype), cval);
    }

    private flattenCallTypeFunctionExpression(exp: CallTypeFunctionExpression): IRExpression {
        if(exp.isSpecialCall) {
            if(exp.name === "meld") {
                return this.flattenCallTypeFunctionSpecialExpressionMeld(exp);
            }
            else {
                return this.flattenCallTypeFunctionSpecialExpressionTFrom(exp);
            }
        }

        const fdecl = exp.resolvedFunction as TypeFunctionDecl;

        const haspreconds = fdecl.preconditions.length > 0;
        const haspostconds = fdecl.postconditions.length > 0;
        const [iname, _] = (this.currentMonoInvIdMap as Map<number, [string, string]>).get(exp.monoinvid as number) as [string, string];

        const tmapper = TemplateNameMapper.generateTemplateMappingForTypeDecl(this.tproc(exp.resolvedDeclType as TypeSignature) as NominalTypeSignature);
        const imapper = this.generateLocalTemplateMapping(fdecl.terms.map((t) => t.name), exp.terms);
        const fullmapper = TemplateNameMapper.tryMerge(tmapper, imapper);
        const aargs = this.flattenInvokeArgs(haspreconds, haspostconds, exp.shuffleinfo, fdecl.params, exp.args, exp.resttype, exp.restinfo, fullmapper);

        //do preconditions as needed
        for(let i = 0; i < fdecl.preconditions.length; ++i) {
            const invdecl = fdecl.preconditions[i];
            this.pushStatement(new IRPreconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, aargs));
        } 

        if(!exp.args.hasSpecialRef()) {
            if(!haspostconds) {
                return new IRInvokeSimpleExpression(iname, aargs);
            }
            else {
                const tmpres = this.generateTempVarName();
                this.pushStatement(new IRTempAssignStdInvokeStatement(tmpres, this.processTypeSignature(exp.getType()), new IRInvokeSimpleExpression(iname, aargs)));

                //do postconditions as needed
                const postargs = [new IRAccessTempVariableExpression(tmpres), ...aargs]
                for(let i = 0; i < fdecl.postconditions.length; ++i) {
                    const invdecl = fdecl.postconditions[i];
                    this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, postargs));
                } 

                return new IRAccessTempVariableExpression(tmpres);
            }
        }
        else {
            const srpos = exp.shuffleinfo.findIndex((si) => exp.args.args[si[0]] instanceof PassingArgumentValue);
            const ii = exp.shuffleinfo[srpos][0];
            const passarg = exp.args.args[ii] as PassingArgumentValue;
            const ivar = (passarg.exp as AccessVariableExpression).srcname;
            const ivartype = this.processTypeSignature((passarg.exp as AccessVariableExpression).getType());
            
           if(!haspostconds) {
                return new IRInvokeSimpleWithImplicitsExpression(iname, aargs, ii, ivar, ivartype, this.convertPassingKind(passarg.kind));
            }
            else {
                let tmppass: number | undefined = undefined;
                if(passarg.kind !== "out" && passarg.kind !== "out?") {
                    tmppass = this.generateTempVarName();
                    this.pushStatement(new IRTempAssignExpressionStatement(tmppass, ivartype, aargs[srpos]));
                }

                const tmpres = this.generateTempVarName();
                this.pushStatement(new IRTempAssignRefInvokeStatement(tmpres, this.processTypeSignature(exp.getType()), ivar, ivartype, this.convertPassingKind(passarg.kind), new IRInvokeSimpleWithImplicitsExpression(iname, aargs, ii, ivar, ivartype, this.convertPassingKind(passarg.kind))));
            
                //do postconditions as needed
                let postargs = [new IRAccessTempVariableExpression(tmpres), ...aargs];
                if(tmppass !== undefined) {
                    postargs = [new IRAccessTempVariableExpression(tmpres), new IRAccessTempVariableExpression(tmppass), ...postargs];
                }

                for(let i = 0; i < fdecl.postconditions.length; ++i) {
                    const invdecl = fdecl.postconditions[i];
                    this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, postargs));
                } 

                return new IRAccessTempVariableExpression(tmpres);
            }
        }
    }

    private flattenConstructorLambdaExpression(exp: ConstructorLambdaExpression): IRExpression {
        const lptype = new IRLambdaParameterPackTypeSignature((this.currentLambdaConsMap as Map<number, string>).get(exp.monomorphizedUID as number) as string);
        this.lpacks.push(lptype);

        const iidecl = (this.currentNamespaceInstantiation as NamespaceInstantiationInfo).lambdas.get(lptype.tkeystr) as LambdaInstantiationInfo;
        
        const lcaptures = exp.lcaptures as { vname: string, vtype: TypeSignature, ocapture: "local" | "param" | "outer" }[];
        const vexps = iidecl.capturedVars.map((vv) => {
            const ccap = lcaptures.find((lc) => lc.vname === vv[0]) as { vname: string, vtype: TypeSignature, ocapture: "local" | "param" | "outer" };
            if(ccap.ocapture === "outer") {
                return new IRAccessCapturedVariableExpression(vv[0]);
            }
            else if(ccap.ocapture === "param") {
                return new IRAccessParameterVariableExpression(vv[0]);
            }
            else {
                return new IRAccessLocalVariableExpression(vv[0]);
            }
        });
        const lexps = iidecl.capturedLambdas.map((vv) => {
            const ccap = lcaptures.find((lc) => lc.vname === vv.pname) as { vname: string, vtype: TypeSignature, ocapture: "local" | "param" | "outer" };
            if(ccap.ocapture === "outer") {
                return new IRAccessCapturedVariableExpression(vv.pname);
            }
            else if(ccap.ocapture === "param") {
                return new IRAccessParameterVariableExpression(vv.pname);
            }
            else {
                return new IRAccessLocalVariableExpression(vv.pname);
            }
        });

        return new IRConstructorLambdaExpression(lptype, [...vexps, ...lexps]);
    }

    private flattenLambdaInvokeExpression(exp: LambdaInvokeExpression): IRExpression {
        const [iname, _] = (this.currentMonoInvIdMap as Map<number, [string, string]>).get(exp.monoinvid as number) as [string, string];

        const aargs: IRSimpleExpression[] = [exp.isCapturedLambda ? new IRAccessCapturedVariableExpression(exp.name) :  new IRAccessParameterVariableExpression(exp.name)];
        for(let i = 0; i < exp.args.args.length; ++i) {
            const ftype = this.tproc((exp.lambda as LambdaTypeSignature).params[i].type);
            
            const eexp = exp.args.args[i] as StdArgumentValue;
            const sexp = this.flattenExpression(eexp.exp);
            const cexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, eexp.exp.getType()), eexp.exp.getType(), ftype);

            aargs.push(cexp);
        }

        //do rest parameter as needed
        if(exp.resttype !== undefined) {
            assert(false, "rest parameters not yet implemented in flattenCallNamespaceFunctionExpression");
        }

        if(!exp.args.hasSpecialRef()) {
            return new IRInvokeSimpleExpression(iname, aargs);
        }
        else {
            const srpos = exp.args.args.findIndex((si) => si instanceof PassingArgumentValue);
            const passarg = exp.args.args[srpos] as PassingArgumentValue;
            const ivar = (passarg.exp as AccessVariableExpression).srcname;
            const ivartype = this.processTypeSignature((passarg.exp as AccessVariableExpression).getType());
            
            return new IRInvokeSimpleWithImplicitsExpression(iname, aargs, srpos, ivar, ivartype, this.convertPassingKind(passarg.kind));
        }
    }

    private flattenPostfixAccessFromName(exp: PostfixAccessFromName, rootexp: IRSimpleExpression, roottype: TypeSignature): IRExpression {
        const fdecl = exp.fieldDecl as MemberFieldDecl;
        const indecl = this.tproc(exp.declaredInType as TypeSignature) as NominalTypeSignature;

        const irroottype = this.processTypeSignature(roottype) as IRNominalTypeSignature;
        const irftype = this.processTypeSignature(exp.fieldType as TypeSignature);
        if(fdecl.isSpecialAccess) {
            return new IRAccessFieldSpecialExpression(irroottype, rootexp, irroottype, fdecl.name, irftype);
        }
        else {
            if(exp.isdirect) {
                return new IRAccessFieldDirectExpression(irroottype, rootexp, this.processTypeSignature(indecl), fdecl.name, irftype);
            }
            else {
                return new IRAccessFieldVirtualExpression(irroottype, rootexp, this.processTypeSignature(indecl), fdecl.name, irftype);
            }
        }
    }

    private flattenPostfixProjectFromNames(exp: PostfixProjectFromNames, rootexp: IRSimpleExpression, roottype: TypeSignature): IRExpression {
        assert(false, "ASMToIRConverter::flattenPostfixProjectFromNames - Not Implemented");
    }

    private flattenPostfixAccessFromIndex(exp: PostfixAccessFromIndex, rootexp: IRSimpleExpression, roottype: TypeSignature): IRExpression {
        const eltype = this.processTypeSignature(roottype) as IREListTypeSignature;
        return new IRAccessEListIndexExpression(eltype, rootexp, exp.idx);
    }

    private flattenPostfixIsTest(exp: PostfixIsTest, rootexp: IRSimpleExpression, roottype: TypeSignature): IRExpression {
        return this.processITestAsBoolean(roottype, rootexp, exp.ttest);
    }

    private flattenPostfixAsConvert(exp: PostfixAsConvert, rootexp: IRSimpleExpression, roottype: TypeSignature): IRExpression {
        if(exp.alwaysSucceeds) {
            const sexp = this.makeExpressionSimple(rootexp, roottype);

            const [ttop, _] = this.processITestAsConvertFlow(this.tproc(roottype), sexp, exp.ttest, this.tproc(exp.getType()), undefined);
            return ttop as IRSimpleExpression;
        }
        else {
            const iexp = this.makeExpressionImmediate(rootexp, roottype);
            const testop = this.processITestAsBoolean(roottype, iexp, exp.ttest);

            if(testop instanceof IRLiteralBoolExpression) {
                if(testop.value) {
                    const [ttop, _] = this.processITestAsConvertFlow(this.tproc(roottype), iexp, exp.ttest, this.tproc(exp.getType()), undefined);
                    return ttop as IRSimpleExpression;
                }
                else {
                    //If we optimize out later we could handle in a pass like the one where we cleanup copy propagation after we know allocation sizes
                    assert(false, "Todo: extra fails operation which we then optimize out later -- or make this a real error case?");
                }
            }
            else {
                const typeassert = new IRErrorTypeAssertionCheckStatement(this.currentFile as string, this.convertSourceInfo(exp.sinfo), undefined, this.registerError(this.currentFile as string, this.convertSourceInfo(exp.sinfo), "runtime"), testop);
                this.pushStatement(typeassert);

                const [ttop, _] = this.processITestAsConvertFlow(this.tproc(roottype), iexp, exp.ttest, this.tproc(exp.getType()), undefined);
                return ttop as IRSimpleExpression;
            }
        }
    }

    private flattenPostfixAssignFields(exp: PostfixAssignFields, rootexp: IRSimpleExpression, roottype: TypeSignature): IRExpression {
       const utype = this.tproc(exp.updatetype as TypeSignature) as NominalTypeSignature;

        let svars: {fname: string, fexp: IRSimpleExpression}[] = [];
            
        this.pushStatementBlock();
        for(let i = 0; i < exp.updates.length; ++i) {
            const update = exp.updateinfo[i];

            //TODO: later the type checker will flag the binders that are actually used here -- for now dead var elim should get this anyway

            const ftype = this.processTypeSignature(update.fieldtype as TypeSignature);
            const declintype = this.processTypeSignature(roottype as TypeSignature);
            const bname = `$${update.fieldname}`;
            const lfexp = new IRAccessFieldDirectExpression(this.processTypeSignature(utype), rootexp, declintype, update.fieldname, ftype);
            this.pushStatement(new IRVariableInitializationStatement(bname, ftype, lfexp, true));

            const fexp = exp.updates.find((ue) => ue[0] === update.fieldname) as [string, Expression];
            const fval = this.flattenExpression(fexp[1]) as IRImmediateExpression;

            svars.push({fname: update.fieldname, fexp: fval});
        }

        const udecl = utype.decl as AbstractEntityTypeDecl;
        const tbinds = this.generateLocalTemplateMapping(udecl.terms.map((t) => t.name), utype.alltermargs);

        let cargs = udecl.saturatedBFieldInfo.map((bfi) => {
            const svar = svars.find((sv) => sv.fname === bfi.name);
            if(svar !== undefined) {
                return svar.fexp;
            }
            else {
                const indecl = tbinds !== undefined ? bfi.containingtype.remapTemplateBindings(tbinds) : bfi.containingtype;
                const ftype = tbinds !== undefined ? bfi.type.remapTemplateBindings(tbinds) : bfi.type;

                return new IRAccessFieldDirectExpression(this.processTypeSignature(utype), rootexp, this.processTypeSignature(indecl), bfi.name, this.processTypeSignature(ftype));
            }
        });

        if(udecl.allInvariants.length !== 0) {
            const oargs = cargs;
            cargs = [];
            for(let i = 0; i < udecl.saturatedBFieldInfo.length; ++i) {
                const bfi = udecl.saturatedBFieldInfo[i];
                const oarg = oargs[i];

                cargs.push(this.makeExpressionImmediate(oarg, tbinds !== undefined ? bfi.type.remapTemplateBindings(tbinds) : bfi.type));
            }

             const invchecks = udecl.allInvariants.map<IREntityInvariantCheckStatement>((invdecl) => {
                const intype = tbinds !== undefined ? invdecl.containingtype.remapTemplateBindings(tbinds) : invdecl.containingtype;
                const targs = cargs.slice(0, invdecl.containingtype.decl.saturatedBFieldInfo.length) as IRImmediateExpression[]
                return new IREntityInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(intype).tkeystr, invdecl.ii, targs);
            });
                
            this.pushStatements(invchecks);
        }

        const ttvid = this.generateTempVarName();
        const consexp = new IRConstructorStandardEntityExpression(this.processTypeSignature(utype), cargs);
        const stmts = this.popStatementBlock();

        if(stmts.length === 0) {
            this.pushStatement(new IRTempAssignDirectConstructorStatement(ttvid, this.processTypeSignature(utype), consexp));
        }
        else {
            this.pushStatement(new IRTempAssignMultiStepStatement(ttvid, this.processTypeSignature(utype), stmts, consexp));
        }

        return new IRAccessTempVariableExpression(ttvid);
    }

    private flattenPostfixSliceOperator(exp: PostfixSliceOperator, rootexp: IRSimpleExpression, roottype: TypeSignature): IRExpression {
        assert(false, "ASMToIRConverter::flattenPostfixSliceOperator - Not Implemented");
    }

    private flattenPostfixInvoke(exp: PostfixInvoke, rootexp: IRSimpleExpression, roottype: TypeSignature): IRExpression {
        const mdecl = exp.resolvedMethodDecl as MethodDecl;
        const mimpl = exp.resolvedMethodImpl || exp.resolvedMethodDecl as MethodDecl;

        const haspreconds = mdecl.preconditions.length > 0;
        const haspostconds = mdecl.postconditions.length > 0;
        const [iname, dname] = (this.currentMonoInvIdMap as Map<number, [string, string]>).get(exp.monoinvid as number) as [string, string];

        let rexp: IRSimpleExpression;
        if(exp.resolvedImplType !== undefined) {
            const convexp = this.makeCoercionExplicitAsNeeded(rootexp, this.tproc(roottype), this.tproc(exp.resolvedImplType));
            rexp = (haspreconds || haspostconds) ? this.makeExpressionImmediate(convexp, this.tproc(exp.resolvedImplType)) : convexp;
        }
        else {
            const convexp = this.makeCoercionExplicitAsNeeded(rootexp, this.tproc(roottype), this.tproc(exp.resolvedDeclType as TypeSignature));
            rexp = (haspreconds || haspostconds) ? this.makeExpressionImmediate(convexp, this.tproc(exp.resolvedDeclType as TypeSignature)) : convexp;
        }

        const tmapper = TemplateNameMapper.generateTemplateMappingForTypeDecl(this.tproc(exp.resolvedDeclType as TypeSignature) as NominalTypeSignature);
        const imapper = this.generateLocalTemplateMapping(mimpl.terms.map((t) => t.name), exp.terms);
        const fullmapper = TemplateNameMapper.tryMerge(tmapper, imapper);
        const aargs = [rexp, ...this.flattenInvokeArgs(haspreconds, haspostconds, exp.shuffleinfo, mimpl.params, exp.args, exp.resttype, exp.restinfo, fullmapper)];
        
        let cargs: IRImmediateExpression[] = [];
        if(haspreconds || haspostconds) {
            let checkexp: IRImmediateExpression;
        
            const adjustexp = this.makeCoercionExplicitAsNeeded(rexp, this.tproc(exp.resolvedImplType ?? (exp.resolvedDeclType as TypeSignature)), this.tproc(exp.resolvedDeclType as TypeSignature));
            if(adjustexp instanceof IRImmediateExpression) {
                checkexp = adjustexp;
            }
            else {
                checkexp = this.makeExpressionImmediate(adjustexp, this.tproc(exp.resolvedDeclType as TypeSignature));
            }
            cargs = [checkexp, ...aargs.slice(1)];
        }

        //do preconditions as needed
        for(let i = 0; i < mdecl.preconditions.length; ++i) {
            const invdecl = mdecl.preconditions[i];
            this.pushStatement(new IRPreconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), dname, invdecl.ii, cargs));
        } 

        if(!exp.args.hasSpecialRef()) {
            if(!haspostconds) {
                return new IRInvokeSimpleExpression(iname, aargs);
            }
            else {
                const tmpres = this.generateTempVarName();
                this.pushStatement(new IRTempAssignStdInvokeStatement(tmpres, this.processTypeSignature(exp.getType()), new IRInvokeSimpleExpression(iname, aargs)));

                //do postconditions as needed
                const postargs = [new IRAccessTempVariableExpression(tmpres), ...cargs]
                for(let i = 0; i < mdecl.postconditions.length; ++i) {
                    const invdecl = mdecl.postconditions[i];
                    this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), dname, invdecl.ii, postargs));
                } 

                return new IRAccessTempVariableExpression(tmpres);
            }
        }
        else {
            const srpos = exp.shuffleinfo.findIndex((si) => exp.args.args[si[0]] instanceof PassingArgumentValue);
            const ii = exp.shuffleinfo[srpos][0];
            const passarg = exp.args.args[ii] as PassingArgumentValue;
            const ivar = (passarg.exp as AccessVariableExpression).srcname;
            const ivartype = this.processTypeSignature((passarg.exp as AccessVariableExpression).getType());
            
            if(!haspostconds) {
                return new IRInvokeSimpleWithImplicitsExpression(iname, aargs, ii, ivar, ivartype, this.convertPassingKind(passarg.kind));
            }
            else {
                let tmppass: number | undefined = undefined;
                if(passarg.kind !== "out" && passarg.kind !== "out?") {
                    tmppass = this.generateTempVarName();
                    this.pushStatement(new IRTempAssignExpressionStatement(tmppass, ivartype, aargs[srpos]));
                }

                const tmpres = this.generateTempVarName();
                this.pushStatement(new IRTempAssignRefInvokeStatement(tmpres, this.processTypeSignature(exp.getType()), ivar, ivartype, this.convertPassingKind(passarg.kind), new IRInvokeSimpleWithImplicitsExpression(iname, aargs, ii, ivar, ivartype, this.convertPassingKind(passarg.kind))));
            
                //do postconditions as needed
                let postargs = [new IRAccessTempVariableExpression(tmpres), ...cargs];
                if(tmppass !== undefined) {
                    postargs = [new IRAccessTempVariableExpression(tmpres), new IRAccessTempVariableExpression(tmppass), ...postargs];
                }

                for(let i = 0; i < mdecl.postconditions.length; ++i) {
                    const invdecl = mdecl.postconditions[i];
                    this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), dname, invdecl.ii, postargs));
                } 

                return new IRAccessTempVariableExpression(tmpres);
            }
        }
    }

    private flattenPostfixOp(exp: PostfixOp): IRExpression {
        let eexp = this.flattenExpression(exp.rootExp);
        let eexptype = this.tproc(exp.rootExp.getType());

        for(let i = 0; i < exp.ops.length; ++i) {
            const op = exp.ops[i];

            const scurr = this.makeExpressionSimple(eexp, eexptype);
            switch(op.tag) {
                case PostfixOpTag.PostfixAccessFromName: {
                    eexp = this.flattenPostfixAccessFromName(op as PostfixAccessFromName, scurr, eexptype);
                    eexptype = this.tproc(op.getType());
                    break;
                }
                case PostfixOpTag.PostfixProjectFromNames: {
                    eexp = this.flattenPostfixProjectFromNames(op as PostfixProjectFromNames, scurr, eexptype);
                    eexptype = this.tproc(op.getType());
                    break;
                }
                case PostfixOpTag.PostfixAccessFromIndex: {
                    eexp = this.flattenPostfixAccessFromIndex(op as PostfixAccessFromIndex, scurr, eexptype);
                    eexptype = this.tproc(op.getType());
                    break;
                }
                case PostfixOpTag.PostfixIsTest: {
                    eexp = this.flattenPostfixIsTest(op as PostfixIsTest, scurr, eexptype);
                    eexptype = this.tproc(op.getType());
                    break;
                }
                case PostfixOpTag.PostfixAsConvert: {
                    eexp = this.flattenPostfixAsConvert(op as PostfixAsConvert, scurr, eexptype);
                    eexptype = this.tproc(op.getType());
                    break;
                }
                case PostfixOpTag.PostfixAssignFields: {
                    eexp = this.flattenPostfixAssignFields(op as PostfixAssignFields, scurr, eexptype);
                    eexptype = this.tproc(op.getType());
                    break;
                }
                case PostfixOpTag.PostfixSliceOperator: {
                    eexp = this.flattenPostfixSliceOperator(op as PostfixSliceOperator, scurr, eexptype);
                    eexptype = this.tproc(op.getType());
                    break;
                }
                case PostfixOpTag.PostfixInvoke: {
                    eexp = this.flattenPostfixInvoke(op as PostfixInvoke, scurr, eexptype);
                    eexptype = this.tproc(op.getType());
                    break;
                }
                default: {
                    assert(false, "missing case in PostfixOpTag");
                }
            }
        }

        return eexp;
    }

    private unwrapBinArgs(left: IRExpression, right: IRExpression, lefttype: TypeSignature, righttype: TypeSignature): [IRSimpleExpression, IRSimpleExpression] {
        const lsimp = this.makeExpressionSimple(left, lefttype);
        const rsimp = this.makeExpressionSimple(right, righttype);
        
        const lres = ((lefttype instanceof NominalTypeSignature) && (lefttype.decl instanceof TypedeclTypeDecl)) ? new IRAccessTypeDeclValueExpression(this.processTypeSignature(lefttype), lsimp) : lsimp;
        const rres = ((righttype instanceof NominalTypeSignature) && (righttype.decl instanceof TypedeclTypeDecl)) ? new IRAccessTypeDeclValueExpression(this.processTypeSignature(righttype), rsimp) : rsimp;

        return [lres, rres];
    }

    private needsAddCheck(opchk: "Nat" | "Int" | "ChkNat" | "ChkInt" | "Float"): boolean {
        if(opchk === "ChkNat" || opchk === "ChkInt") {
            return false;
        }

        return true;
    }

    private needsSubCheck(opchk: "Nat" | "Int" | "ChkNat" | "ChkInt" | "Float"): boolean {
        if(opchk === "ChkInt") {
            return false;
        }

        return true;
    }

    private needsMultCheck(opchk: "Nat" | "Int" | "ChkNat" | "ChkInt" | "Float"): boolean {
        if(opchk === "ChkNat" || opchk === "ChkInt") {
            return false;
        }

        return true;
    }

    private needsDivCheck(rhs: Expression, opchk: "Nat" | "Int" | "ChkNat" | "ChkInt" | "Float"): boolean {
        if(!(rhs instanceof LiteralSimpleExpression)) {
            return true;
        }

        const rval = (rhs as LiteralSimpleExpression).value;
        if(opchk === "Nat") {
            return /[+-]?0n/.test(rval);
        }
        else if(opchk === "Int") {
            return /[+-]?0i/.test(rval);
        }
        else if(opchk === "ChkNat") {
            return /[+-]?0N/.test(rval);
        }
        else if(opchk === "ChkInt") {
            return /[+-]?0I/.test(rval);
        }
        else if(opchk === "Float") {
            return /[+-]?0\.0+f/.test(rval);
        }
        else {
            return true;
        }
    }

    private flattenListConstructor(decl: ListTypeDecl, exp: ConstructorPrimaryExpression): IRExpression {
        const tcons = this.tproc(exp.ctype) as NominalTypeSignature;
        
        if(exp.args.args.length === 0) {
            return new IRConstructorListEmptyExpression(this.processTypeSignature(tcons));
        }
        else {
            if(exp.args.args.every((a) => a instanceof PositionalArgumentValue)) {
                const aargs: IRSimpleExpression[] = [];
                for(let i = 0; i < exp.args.args.length; ++i) {
                    const eexp = exp.args.args[i] as PositionalArgumentValue;
                    const sexp = this.flattenExpression(eexp.exp);
                    const cexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, eexp.exp.getType()), eexp.exp.getType(), tcons.alltermargs[0]);

                    aargs.push(cexp);
                }

                return new IRConstructorListSingletonsExpression(this.processTypeSignature(tcons), aargs);
            }
            else {
                if(exp.args.args.length === 1 && exp.args.args[0] instanceof SpreadArgumentValue && ((exp.args.args[0].exp.getType() as NominalTypeSignature).decl instanceof ListTypeDecl)) {
                    const ptl = this.makeExpressionSimple(this.flattenExpression(exp.args.args[0].exp), exp.args.args[0].exp.getType());
                    return new IRConstructorListPassthroughExpression(this.processTypeSignature(tcons), ptl);
                }
                else {
                    const aargs: { kind: "positional" | "directappend" | "spreadappend", value: IRSimpleExpression }[] = [];
                    for(let i = 0; i < exp.args.args.length; ++i) {
                        const eexp = exp.args.args[i] as StdArgumentValue;
                        const sexp = this.makeExpressionSimple(this.flattenExpression(eexp.exp), eexp.exp.getType());

                        if(eexp instanceof PositionalArgumentValue) {
                            const cexp = this.makeCoercionExplicitAsNeeded(sexp, eexp.exp.getType(), tcons.alltermargs[0]);
                            aargs.push({ kind: "positional", value: cexp });
                        }
                        else {
                            if((eexp.exp.getType() as NominalTypeSignature).decl instanceof ListTypeDecl) {
                                aargs.push({ kind: "directappend", value: this.makeExpressionSimple(sexp, eexp.exp.getType()) });
                            }
                            else {
                                aargs.push({ kind: "spreadappend", value: this.makeExpressionImmediate(sexp, eexp.exp.getType()) });
                            }
                        }
                    }

                    return new IRConstructorListMixedExpression(this.processTypeSignature(tcons), aargs);
                }
            }
        }
    }

    private flattenSetConstructor(cdecl: SetTypeDecl, exp: ConstructorPrimaryExpression): IRExpression {
        const tcons = this.tproc(exp.ctype) as NominalTypeSignature;
        
        if(exp.args.args.length === 0) {
            return new IRConstructorSetEmptyExpression(this.processTypeSignature(tcons));
        }
        else {
            if(exp.args.args.every((a) => a instanceof PositionalArgumentValue)) {
                const aargs: IRSimpleExpression[] = [];
                for(let i = 0; i < exp.args.args.length; ++i) {
                    const eexp = exp.args.args[i] as PositionalArgumentValue;
                    const sexp = this.flattenExpression(eexp.exp); //By construction this is always of the right type (only one possibility)
                    const cexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, eexp.exp.getType()), eexp.exp.getType(), tcons.alltermargs[0]);

                    aargs.push(cexp);
                }

                return new IRConstructorSetSingletonsExpression(this.processTypeSignature(tcons), aargs);
            }
            else {
                assert(false, "ASMToIRConverter::flattenSetConstructor - spread and mixed args not implemented");
            }
        }
    }

    private flattenMapConstructor(decl: MapTypeDecl, exp: ConstructorPrimaryExpression): IRExpression {
        const tcons = this.tproc(exp.ctype) as NominalTypeSignature;
        
        if(exp.args.args.length === 0) {
            return new IRConstructorMapEmptyExpression(this.processTypeSignature(tcons));
        }
        else {
            if(exp.args.args.every((a) => a instanceof PositionalArgumentValue)) {
                const aargs: IRSimpleExpression[] = [];
                for(let i = 0; i < exp.args.args.length; ++i) {
                    const eexp = exp.args.args[i] as PositionalArgumentValue;
                    const sexp = this.flattenExpression(eexp.exp); //By construction this is always of the right type (only one possibility)

                    aargs.push(sexp);
                }

                return new IRConstructorMapSingletonsExpression(this.processTypeSignature(tcons), aargs);
            }
            else {
                assert(false, "ASMToIRConverter::flattenMapConstructor - spread and mixed args not implemented");
            }
        }
    }

    private flattenCollectionConstructor(cdecl: AbstractCollectionTypeDecl, exp: ConstructorPrimaryExpression): IRExpression {
        if(cdecl instanceof ListTypeDecl) {
            return this.flattenListConstructor(cdecl, exp);
        }
        else if(cdecl instanceof SetTypeDecl) {
            return this.flattenSetConstructor(cdecl, exp);
        }
        else if(cdecl instanceof MapTypeDecl) {
            return this.flattenMapConstructor(cdecl, exp);
        }
        else {
            assert(false, "ASMToIRConverter::flattenCollectionConstructor - Not Implemented");
        }
    }
    
    private flattenStandardConstructor(decl: AbstractEntityTypeDecl, exp: ConstructorPrimaryExpression): IRConstructExpression {
        const tcons = this.tproc(exp.ctype) as NominalTypeSignature;
        const imapper = this.generateLocalTemplateMapping(decl.terms.map((t) => t.name), tcons.alltermargs);

        const defaulttags: ([NominalTypeSignature, string, TypeSignature] | IRSimpleExpression | undefined)[]  = decl.saturatedBFieldInfo.map((f) =>  {
            if(!f.hasdefault) {
                return undefined;
            }
            
            const ftype = this.applyLocalTemplateMapping(f.type, imapper);
            const cctype = this.applyLocalTemplateMapping(f.containingtype, imapper)

            const eexp = this.assembly.resolveFieldDeclDefaultExpFromTypeSignature(f.containingtype, f.name) as Expression;
            const tbinds = TemplateNameMapper.tryMerge(this.currentBinds, TemplateNameMapper.generateTemplateMappingForTypeDecl(this.tproc(cctype) as NominalTypeSignature));

            const crexp = this.assembly.tryReduceConstantExpression(eexp, tbinds);
            if(crexp !== undefined) {
                    const sexp = this.flattenExpression(crexp);
                    const cexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, crexp.getType()), crexp.getType(), ftype);

                    return this.makeExpressionImmediate(cexp, ftype);
            }
            else {
                return [this.tproc(cctype) as NominalTypeSignature, f.name, this.tproc(ftype)] as [NominalTypeSignature, string, TypeSignature];
            }
        });

        const hasinvchks = decl.allInvariants.length !== 0;
        const hasdefaults = defaulttags.some((dt) => dt !== undefined && Array.isArray(dt));

        const aargs: (IRSimpleExpression | undefined)[] = [];
        for(let i = 0; i < exp.shuffleinfo.length; ++i) {
            const ii = exp.shuffleinfo[i];
            const finfo = decl.saturatedBFieldInfo[i];
            const ftype = this.applyLocalTemplateMapping(finfo.type, imapper);
            
            if(ii[0] === -1) {
                const bt = defaulttags[i];

                if(Array.isArray(bt)) {
                    aargs.push(undefined);
                }
                else {
                    aargs.push(bt as IRSimpleExpression);
                }
            }
            else {
                const eexp = exp.args.args[ii[0]] as StdArgumentValue;
                const sexp = this.flattenExpression(eexp.exp);
                const cexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, eexp.exp.getType()), eexp.exp.getType(), ftype);

                const fexp = (hasinvchks || hasdefaults) ? this.makeExpressionImmediate(cexp, ftype) : cexp;
                aargs.push(fexp);
            }
        }

        if(hasdefaults) {
            for(let i = 0; i < defaulttags.length; ++i) {
                if(Array.isArray(defaulttags[i]) && aargs[i] === undefined) {
                    const dfinfo = defaulttags[i] as [NominalTypeSignature, string, TypeSignature];

                    const ffargnames = dfinfo[0].decl.saturatedBFieldInfo.map<string>((bf) => bf.name);
                    const dargs: (IRImmediateExpression | undefined)[] = ffargnames.map<IRImmediateExpression | undefined>((aname) => {
                        const aaidx = decl.saturatedBFieldInfo.findIndex((bf) => bf.name === aname);
                        assert(aaidx !== -1, "invariant arg name not found in field list");

                        return aargs[aaidx];
                    });

                    const tmpname = this.generateTempVarName();
                    const dcons = new IRConstructorGenerateDefaultFieldStatement(tmpname, this.processTypeSignature(dfinfo[0]), dfinfo[1], this.processTypeSignature(dfinfo[2]), dargs.filter((v) => v !== undefined) as IRImmediateExpression[]);
                    this.pushStatement(dcons);

                    aargs[i] = new IRAccessTempVariableExpression(tmpname);
                }
            }
        }

        //do invariants as needed (on appropriate sets of args
        for(let i = 0; i < decl.allInvariants.length; ++i) {
            const invdecl = decl.allInvariants[i];
            
            const ffargnames = (invdecl.containingtype as NominalTypeSignature).decl.saturatedBFieldInfo.map<string>((bf) => bf.name);
            const args: IRImmediateExpression[] = ffargnames.map<IRImmediateExpression>((aname) => {
                const aaidx = decl.saturatedBFieldInfo.findIndex((bf) => bf.name === aname);
                assert(aaidx !== -1, "invariant arg name not found in field list");

                return aargs[aaidx] as IRImmediateExpression;
            });

            const intype = imapper !== undefined ? invdecl.containingtype.remapTemplateBindings(imapper) : invdecl.containingtype;
            this.pushStatement(new IREntityInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(intype).tkeystr, invdecl.ii, args));
        }

        return new IRConstructorStandardEntityExpression(this.processTypeSignature(exp.ctype), aargs as IRSimpleExpression[]);
    }

    private flattenSpecialConstructableConstructor(cdecl: ConstructableTypeDecl, exp: ConstructorPrimaryExpression): IRSimpleExpression {
        const ctype = this.tproc(exp.ctype) as NominalTypeSignature;

        if(cdecl instanceof OkTypeDecl) {
            const argt = this.tproc((exp.args.args[0] as StdArgumentValue).exp.getType());
            const arg = this.makeExpressionSimple(this.flattenExpression((exp.args.args[0] as StdArgumentValue).exp), argt);
            const targ = this.makeCoercionExplicitAsNeeded(arg, argt, ctype.alltermargs[0]);

            return new IRConstructorOkTypeExpression(this.processTypeSignature(ctype), targ);
        }
        else if(cdecl instanceof FailTypeDecl) {
            const argt = this.tproc((exp.args.args[0] as StdArgumentValue).exp.getType());
            const arg = this.makeExpressionSimple(this.flattenExpression((exp.args.args[0] as StdArgumentValue).exp), argt);
            const targ = this.makeCoercionExplicitAsNeeded(arg, argt, ctype.alltermargs[1]);

            return new IRConstructorFailTypeExpression(this.processTypeSignature(ctype), targ);
        }
        else if((cdecl instanceof APIErrorTypeDecl) || (cdecl instanceof APIRejectedTypeDecl) || (cdecl instanceof APIDeniedTypeDecl) || (cdecl instanceof APIDroppedTypeDecl) || (cdecl instanceof APISuccessTypeDecl)) {
            assert(false, "ASMToIRConverter::flattenSpecialConstructableConstructor - Not Implemented");
        }
        else if(cdecl instanceof SomeTypeDecl) {
            const argt = this.tproc((exp.args.args[0] as StdArgumentValue).exp.getType());
            const arg = this.makeExpressionSimple(this.flattenExpression((exp.args.args[0] as StdArgumentValue).exp), argt);
            const targ = this.makeCoercionExplicitAsNeeded(arg, argt, ctype.alltermargs[0]);

            return new IRConstructorSomeTypeExpression(this.processTypeSignature(ctype), targ);
        }
        else {
            const kargt = this.tproc((exp.args.args[0] as StdArgumentValue).exp.getType());
            const karg = this.makeExpressionSimple(this.flattenExpression((exp.args.args[0] as StdArgumentValue).exp), kargt);
            const ktarg = this.makeCoercionExplicitAsNeeded(karg, kargt, ctype.alltermargs[0]);

            const vargt = this.tproc((exp.args.args[1] as StdArgumentValue).exp.getType());
            const varg = this.makeExpressionSimple(this.flattenExpression((exp.args.args[1] as StdArgumentValue).exp), vargt);
            const vtarg = this.makeCoercionExplicitAsNeeded(varg, vargt, ctype.alltermargs[1]);

            return new IRConstructorMapEntryTypeExpression(this.processTypeSignature(ctype), ktarg, vtarg);
        }
    }

    private flattenSpecialTypeDeclConstructor(cdecl: TypedeclTypeDecl, exp: ConstructorPrimaryExpression): IRSimpleExpression {
        const ctype = this.tproc(exp.ctype) as NominalTypeSignature;
        const tdecl = ctype.decl as TypedeclTypeDecl;

        const cargt = this.tproc((exp.args.args[0] as StdArgumentValue).exp.getType());
        let cval = this.makeExpressionSimple(this.flattenExpression((exp.args.args[0] as StdArgumentValue).exp), cargt);
        
        if(tdecl.allInvariants.length !== 0 || tdecl.optofexp !== undefined || tdecl.optsizerng !== undefined) {
            cval = this.makeExpressionImmediate(cval, tdecl.valuetype);
        }

        if(tdecl.optsizerng !== undefined) {
            const mmin = tdecl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.min), tdecl.valuetype), tdecl.valuetype) : undefined;
            const mmax = tdecl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.max), tdecl.valuetype), tdecl.valuetype) : undefined;

            if(tdecl.valuetype.tkeystr === "CString") {
                this.pushStatement(new IRTypeDeclSizeRangeCheckCStringStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), mmin, mmax, cval as IRImmediateExpression));
            }
            else if(tdecl.valuetype.tkeystr === "String") {
                this.pushStatement(new IRTypeDeclSizeRangeCheckUnicodeStringStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), mmin, mmax, cval as IRImmediateExpression));
            }
            else {
                this.pushStatement(new IRTypeDeclNumericRangeCheckStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), mmin, mmax, cval as IRImmediateExpression));
            }
        }

        if(tdecl.optofexp !== undefined) {
            if(tdecl.valuetype.tkeystr === "CString") {
                const regex = this.flattenExpression(tdecl.optofexp) as IRLiteralCRegexExpression;
                this.pushStatement(new IRTypeDeclFormatCheckCStringStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), cval as IRImmediateExpression, regex));
            }
            else {
                const regex = this.flattenExpression(tdecl.optofexp) as IRLiteralUnicodeRegexExpression;
                this.pushStatement(new IRTypeDeclFormatCheckUnicodeStringStatement(tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.registerError(tdecl.file, this.convertSourceInfo(tdecl.sinfo), "userspec"), cval as IRImmediateExpression, regex));
            }
        }

        if(tdecl.allInvariants.length !== 0) {
            const invchecks = tdecl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, cval);
            });
                
            this.pushStatements(invchecks);
        }

        return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(ctype), cval);
    }

    private flattenConstructorPrimaryExpression(exp: ConstructorPrimaryExpression): IRExpression {
        const tsig = this.tproc(exp.ctype) as NominalTypeSignature;
        const decl = tsig.decl;

        if(decl instanceof AbstractCollectionTypeDecl) {
            return this.flattenCollectionConstructor(decl, exp);
        }
        else if(decl instanceof ConstructableTypeDecl) {
            return this.flattenSpecialConstructableConstructor(decl, exp);
        }
        else if(decl instanceof TypedeclTypeDecl) {
            return this.flattenSpecialTypeDeclConstructor(decl, exp);
        }
        else {
            assert(decl instanceof AbstractEntityTypeDecl, "Expected AbstractEntityTypeDecl in flattenConstructorPrimaryExpression");
            return this.flattenStandardConstructor(decl as AbstractEntityTypeDecl, exp);
        }
    }

    private flattenEListConstructorExpression(exp: ConstructorEListExpression): IRExpression {
        const eltype = this.processTypeSignature(exp.getType()) as IREListTypeSignature;
        const values = exp.args.args.map((e) => {
            const aexp = (e as PositionalArgumentValue).exp;
            return this.makeExpressionSimple(this.flattenExpression(aexp), aexp.getType());
        });

        return new IRConstructorEListExpression(eltype, values);
    }

    private flattenSpecialConstructorExpression(exp: SpecialConstructorExpression): IRExpression {
        const ctype = this.tproc(exp.constype as TypeSignature) as NominalTypeSignature;
        
        //always at least one argument for these special constructors
        const argt0 = this.tproc(exp.args[0].getType());
        const arg0 = this.makeExpressionSimple(this.flattenExpression(exp.args[0]), argt0);

        if(exp.rop === "some") {
            const targ = this.makeCoercionExplicitAsNeeded(arg0, argt0, ctype.alltermargs[0]);
            return new IRConstructorSomeTypeExpression(this.processTypeSignature(ctype), targ);
        }
        else if(exp.rop === "ok") {
            const targ = this.makeCoercionExplicitAsNeeded(arg0, argt0, ctype.alltermargs[0]);
            return new IRConstructorOkTypeExpression(this.processTypeSignature(ctype), targ);
        }
        else if (exp.rop === "fail") {
            const targ = this.makeCoercionExplicitAsNeeded(arg0, argt0, ctype.alltermargs[1]);
            return new IRConstructorFailTypeExpression(this.processTypeSignature(ctype), targ);
        }
        else {
            assert(exp.rop === "success");
            const targ = this.makeCoercionExplicitAsNeeded(arg0, argt0, ctype.alltermargs[0]);
            return new IRConstructorAPISuccessTypeExpression(this.processTypeSignature(ctype), targ);
        }
    }

    private flattenExpression(exp: Expression): IRExpression {
        const ttag = exp.tag;

        if(ttag === ExpressionTag.LiteralNoneExpression) {
            return new IRLiteralNoneExpression();
        }
        else if(ttag === ExpressionTag.LiteralBoolExpression) {
            return new IRLiteralBoolExpression((exp as LiteralSimpleExpression).value === "true");
        }
        else if(ttag === ExpressionTag.LiteralNatExpression) {
            return new IRLiteralNatExpression((exp as LiteralSimpleExpression).value.slice(0, -1));
        }
        else if(ttag === ExpressionTag.LiteralIntExpression) {
            return new IRLiteralIntExpression((exp as LiteralSimpleExpression).value.slice(0, -1));
        }
        else if(ttag === ExpressionTag.LiteralChkNatExpression) {
            const ll = (exp as LiteralSimpleExpression).value;
            return new IRLiteralChkNatExpression(ll === "ChkNat::npos" ? ll : ll.slice(0, -1));
        }
        else if(ttag === ExpressionTag.LiteralChkIntExpression) {
            const ll = (exp as LiteralSimpleExpression).value;
            return new IRLiteralChkIntExpression(ll === "ChkInt::npos" ? ll : ll.slice(0, -1));
        }
        else if(ttag === ExpressionTag.LiteralRationalExpression) {
            const rrval = (exp as LiteralSimpleExpression).value;
            const slpos = rrval.indexOf("/");
            
            return new IRLiteralRationalExpression(rrval.slice(0, slpos), rrval.slice(slpos + 1, -1));
        }
        else if(ttag === ExpressionTag.LiteralFloatExpression) {
            return new IRLiteralFloatExpression((exp as LiteralSimpleExpression).value.slice(0, -1));
        }
        else if(ttag === ExpressionTag.LiteralDecimalExpression) {
            return new IRLiteralDecimalExpression((exp as LiteralSimpleExpression).value.slice(0, -1));
        }
        else if(ttag === ExpressionTag.LiteralDecimalDegreeExpression) {
            return new IRLiteralDecimalDegreeExpression((exp as LiteralSimpleExpression).value.slice(0, -2));
        }
        else if(ttag === ExpressionTag.LiteralLatLongCoordinateExpression) {
            const latsplit = (exp as LiteralSimpleExpression).value.indexOf("lat");
            return new IRLiteralLatLongCoordinateExpression((exp as LiteralSimpleExpression).value.slice(0, latsplit), (exp as LiteralSimpleExpression).value.slice(latsplit + 3, -4));
        }
        else if(ttag === ExpressionTag.LiteralComplexNumberExpression) {
            const cnv = (exp as LiteralSimpleExpression).value;
            let spos = cnv.lastIndexOf("+");
            if(spos === -1) {
                spos = cnv.lastIndexOf("-");
            }

            return new IRLiteralComplexExpression(cnv.slice(0, spos), cnv.slice(spos, -1));
        }
        else if(ttag === ExpressionTag.LiteralByteBufferExpression) {
            const bset = (exp as LiteralSimpleExpression).value.slice(3, -1);
            if(bset.length === 0) {
                return new IRLiteralByteBufferExpression([]);
            }
            else {
                const bvals = bset.split(",");
                const bytes = bvals.map((b) => parseInt(b, 16));

                return new IRLiteralByteBufferExpression(bytes);
            }
        }
        else if(ttag === ExpressionTag.LiteralUUIDv4Expression) {
            const bstring = (exp as LiteralSimpleExpression).value.slice(6, -1).replace(/-/g, "");
            let bytes: number[] = [];
            for(let i = 0; i < bstring.length; i += 2) {
                bytes.push(parseInt("0x" + bstring.slice(i, i + 2), 16));
            }

            return new IRLiteralUUIDv4Expression(bytes);
        }
        else if(ttag === ExpressionTag.LiteralUUIDv7Expression) {
            const bstring = (exp as LiteralSimpleExpression).value.slice(6, -1).replace(/-/g, "");
            let bytes: number[] = [];
            for(let i = 0; i < bstring.length; i += 2) {
                bytes.push(parseInt("0x" + bstring.slice(i, i + 2), 16));
            }

            return new IRLiteralUUIDv7Expression(bytes);
        }
        else if(ttag === ExpressionTag.LiteralSHAContentHashExpression) {
            const bstring = (exp as LiteralSimpleExpression).value.slice(5, -1)
            let bytes: number[] = [];
            for(let i = 0; i < bstring.length; i += 2) {
                bytes.push(parseInt("0x" + bstring.slice(i, i + 2), 16));
            }

            return new IRLiteralSHAContentHashExpression(bytes);
        }
        else if(ttag === ExpressionTag.LiteralTZDateTimeExpression) {
            const dstri = (exp as LiteralSimpleExpression).value.split("T@");
            const datepart = ASMToIRConverter.extractLiteralDateInfo(dstri[0]);
            const timepart = ASMToIRConverter.extractLiteralTimeInfo(dstri[1]);

            return new IRLiteralTZDateTimeExpression(datepart, timepart, dstri[2]);
        }
        else if(ttag === ExpressionTag.LiteralTAITimeExpression) {
            const dstri = (exp as LiteralSimpleExpression).value.split("T");
            const datepart = ASMToIRConverter.extractLiteralDateInfo(dstri[0]);
            const timepart = ASMToIRConverter.extractLiteralTimeInfo(dstri[1]);

            return new IRLiteralTAITimeExpression(datepart, timepart);
        }
        else if(ttag === ExpressionTag.LiteralPlainDateExpression) {
            return new IRLiteralPlainDateExpression(ASMToIRConverter.extractLiteralDateInfo((exp as LiteralSimpleExpression).value));
        }
        else if(ttag === ExpressionTag.LiteralPlainTimeExpression) {
            return new IRLiteralPlainTimeExpression(ASMToIRConverter.extractLiteralTimeInfo((exp as LiteralSimpleExpression).value));
        }
        else if(ttag === ExpressionTag.LiteralLogicalTimeExpression) {
            return new IRLiteralLogicalTimeExpression((exp as LiteralSimpleExpression).value.slice(-2));
        }
        else if(ttag === ExpressionTag.LiteralISOTimeStampExpression) {
            const dstri = (exp as LiteralSimpleExpression).value.slice(0, -1).split("T.");
            const datepart = ASMToIRConverter.extractLiteralDateInfo(dstri[0]);
            const timepart = ASMToIRConverter.extractLiteralTimeInfo(dstri[1]);

            return new IRLiteralISOTimeStampExpression(datepart, timepart, Number.parseInt(dstri[2].slice(0, -1), 10));
        }
        else if(ttag === ExpressionTag.LiteralDeltaDateTimeExpression) {
            const sign = (exp as LiteralSimpleExpression).value[0] as "+" | "-";
            const dstri = (exp as LiteralSimpleExpression).value.slice(1).split("T");
            const deltadatepart = ASMToIRConverter.extractLiteralDeltaDateInfo(dstri[0]);
            const deltatimepart = ASMToIRConverter.extractLiteralDeltaTimeInfo(dstri[1]);
            
            return new IRLiteralDeltaDateTimeExpression(sign, deltadatepart, deltatimepart);
        }
        else if(ttag === ExpressionTag.LiteralDeltaISOTimeStampExpression) {
            const sign = (exp as LiteralSimpleExpression).value[0] as "+" | "-";
            const dstri = (exp as LiteralSimpleExpression).value.slice(1, -1).split("T.");
            const deltadatepart = ASMToIRConverter.extractLiteralDeltaDateInfo(dstri[0]);
            const deltatimepart = ASMToIRConverter.extractLiteralDeltaTimeInfo(dstri[1]);
            const deltamilliseconds = BigInt(dstri[2]);

            return new IRLiteralDeltaISOTimeStampExpression(sign, deltadatepart, deltatimepart, deltamilliseconds);
        }
        else if(ttag === ExpressionTag.LiteralDeltaSecondsExpression) {
            const sign = (exp as LiteralSimpleExpression).value[0] as "+" | "-";
            const seconds = (exp as LiteralSimpleExpression).value.slice(1, -2);

            return new IRLiteralDeltaSecondsExpression(sign, seconds);
        }
        else if(ttag === ExpressionTag.LiteralDeltaLogicalExpression) {
            const sign = (exp as LiteralSimpleExpression).value[0] as "+" | "-";
            const ticks = (exp as LiteralSimpleExpression).value.slice(1, -2);

            return new IRLiteralDeltaLogicalTimeExpression(sign, ticks);
        }
        else if(ttag === ExpressionTag.LiteralUnicodeRegexExpression) {
            const rexp = (exp as LiteralRegexExpression);
            const regexinst = this.processURegex(rexp.inns, rexp.value);

            return new IRLiteralUnicodeRegexExpression(regexinst.regexID);
        }
        else if(ttag === ExpressionTag.LiteralCRegexExpression) {
            const rexp = (exp as LiteralRegexExpression);
            const regexinst = this.processCRegex(rexp.inns, rexp.value);

            return new IRLiteralCRegexExpression(regexinst.regexID);
        }
        else if(ttag === ExpressionTag.LiteralByteExpression) {
            const bstr = (exp as LiteralSimpleExpression).value;
            const nval = Number.parseInt(bstr, 16);
            return new IRLiteralByteExpression(nval);
        }
        else if(ttag === ExpressionTag.LiteralCCharExpression) {
            return new IRLiteralCCharExpression(((exp as LiteralSimpleExpression).resolvedValue as string).codePointAt(0) as number);
        }
        else if(ttag === ExpressionTag.LiteralUnicodeCharExpression) {
            return new IRLiteralUnicodeCharExpression(((exp as LiteralSimpleExpression).resolvedValue as string).codePointAt(0) as number);
        }
        else if(ttag === ExpressionTag.LiteralCStringExpression) {
            const slexp = exp as LiteralCStringExpression;
            const bytes = this.processStringBytes(slexp.resolvedValue as string);

            return new IRLiteralCStringExpression(bytes);
        }
        else if(ttag === ExpressionTag.LiteralStringExpression) {
            const slexp = exp as LiteralStringExpression;
            const bytes = this.processStringBytes(slexp.resolvedValue as string);

            return new IRLiteralStringExpression(bytes);
        }
        else if(ttag === ExpressionTag.LiteralFormatStringExpression) {
            const ffmt = exp as LiteralFormatStringExpression;
            const ftype = this.processTypeSignature(ffmt.getType()) as IRFormatStringTypeSignature;
            
            const fmts = ffmt.fmts.map<IRFormatStringComponent>((fmtcomp) => {
                if(fmtcomp instanceof FormatStringTextComponent) {
                    const slexp = fmtcomp as FormatStringTextComponent;
                    const bytes = this.processStringBytes(slexp.resolvedValue as string);

                    return new IRFormatStringTextComponent(bytes);
                }
                else {
                    const argexp = fmtcomp as FormatStringArgComponent;
                    let apos: number;
                    if(/^[0-9]+$/.test(argexp.argPos)) {
                        apos = Number.parseInt(argexp.argPos, 10);
                    }
                    else {
                        apos = ftype.terms.findIndex((t) => t.argname === argexp.argPos);
                    }

                    return new IRFormatStringArgComponent(apos, this.processTypeSignature(argexp.resolvedType as TypeSignature));
                }
            });

            const iidx = this.formatstrings.length;
            const fstring = new IRLiteralFormatStringExpression(iidx, fmts);
            this.formatstrings.push(fstring);

            return fstring;
        }
        else if(ttag === ExpressionTag.LiteralFormatCStringExpression) {
            const ffmt = exp as LiteralFormatCStringExpression;
            const ftype = this.processTypeSignature(ffmt.getType()) as IRFormatStringTypeSignature;

            const fmts = ffmt.fmts.map<IRFormatStringComponent>((fmtcomp) => {
                if(fmtcomp instanceof FormatStringTextComponent) {
                    const slexp = fmtcomp as FormatStringTextComponent;
                    const bytes = this.processStringBytes(slexp.resolvedValue as string);

                    return new IRFormatStringTextComponent(bytes);
                }
                else {
                    const argexp = fmtcomp as FormatStringArgComponent;
                    let apos: number;
                    if(/^[0-9]+$/.test(argexp.argPos)) {
                        apos = Number.parseInt(argexp.argPos, 10);
                    }
                    else {
                        apos = ftype.terms.findIndex((t) => t.argname === argexp.argPos);
                    }
                    
                    return new IRFormatStringArgComponent(apos, this.processTypeSignature(argexp.resolvedType as TypeSignature));
                }
            });

            const iidx = this.formatcstrings.length;
            const fstring = new IRLiteralFormatCStringExpression(iidx, fmts);
            this.formatcstrings.push(fstring);

            return fstring;
        }
        else if(ttag === ExpressionTag.LiteralTypeDeclValueExpression) {
            const tdeclexp = exp as LiteralTypeDeclValueExpression;
            
            const csig = this.processTypeSignature(tdeclexp.constype);
            const iexp = this.flattenExpression(tdeclexp.value);
            if((tdeclexp.constype as NominalTypeSignature).decl.allInvariants.length > 0) {
                const invchecks = (tdeclexp.constype as NominalTypeSignature).decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                    return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, iexp);
                });

                this.pushStatements(invchecks);
            }

            return new IRLiteralTypedExpression(iexp as IRLiteralExpression, csig);
        }
        else if(ttag === ExpressionTag.LiteralTypedStringExpression) {
            let tdeclexp = exp as LiteralTypedStringExpression;
            
            const bytes = this.processStringBytes(tdeclexp.resolvedValue as string);
            const csig = this.processTypeSignature(tdeclexp.constype);
            const iexp = new IRLiteralStringExpression(bytes);

            if((tdeclexp.constype as NominalTypeSignature).decl.allInvariants.length > 0) {
                const invchecks = (tdeclexp.constype as NominalTypeSignature).decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                    return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, iexp);
                });

                this.pushStatements(invchecks);
            }

            return new IRLiteralTypedStringExpression(bytes, csig);
        }
        else if(ttag === ExpressionTag.LiteralTypedCStringExpression) {
            let tdeclexp = exp as LiteralTypedCStringExpression;
            
            const bytes = this.processStringBytes(tdeclexp.resolvedValue as string);
            const csig = this.processTypeSignature(tdeclexp.constype);
            const iexp = new IRLiteralCStringExpression(bytes);

            if((tdeclexp.constype as NominalTypeSignature).decl.allInvariants.length > 0) {
                const invchecks = (tdeclexp.constype as NominalTypeSignature).decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                    return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, iexp);
                });
                
                this.pushStatements(invchecks);
            }

            return new IRLiteralTypedCStringExpression(bytes, csig);
        }
        else if(ttag === ExpressionTag.LiteralTypedFormatStringExpression) {
            const ffmt = exp as LiteralTypedFormatStringExpression;
            const ftype = this.processTypeSignature(ffmt.getType()) as IRFormatStringTypeSignature;

            const fmts = ffmt.fmts.map<IRFormatStringComponent>((fmtcomp) => {
                if(fmtcomp instanceof FormatStringTextComponent) {
                    const slexp = fmtcomp as FormatStringTextComponent;
                    const bytes = this.processStringBytes(slexp.resolvedValue as string);

                    return new IRFormatStringTextComponent(bytes);
                }
                else {
                    const argexp = fmtcomp as FormatStringArgComponent;
                    let apos: number;
                    if(/^[0-9]+$/.test(argexp.argPos)) {
                        apos = Number.parseInt(argexp.argPos, 10);
                    }
                    else {
                        apos = ftype.terms.findIndex((t) => t.argname === argexp.argPos);
                    }

                    return new IRFormatStringArgComponent(apos, this.processTypeSignature(argexp.resolvedType as TypeSignature));
                }
            });

            const iidx = this.formatstrings.length;
            const fstring = new IRLiteralFormatStringExpression(iidx, fmts);
            this.formatstrings.push(fstring);

            return fstring;
        }
        else if(ttag === ExpressionTag.LiteralTypedFormatCStringExpression) {
            const ffmt = exp as LiteralTypedFormatCStringExpression;
            const ftype = this.processTypeSignature(ffmt.getType()) as IRFormatStringTypeSignature;

            const fmts = ffmt.fmts.map<IRFormatStringComponent>((fmtcomp) => {
                if(fmtcomp instanceof FormatStringTextComponent) {
                    const slexp = fmtcomp as FormatStringTextComponent;
                    const bytes = this.processStringBytes(slexp.resolvedValue as string);

                    return new IRFormatStringTextComponent(bytes);
                }
                else {
                    const argexp = fmtcomp as FormatStringArgComponent;
                    let apos: number;
                    if(/^[0-9]+$/.test(argexp.argPos)) {
                        apos = Number.parseInt(argexp.argPos, 10);
                    }
                    else {
                        apos = ftype.terms.findIndex((t) => t.argname === argexp.argPos);
                    }

                    return new IRFormatStringArgComponent(apos, this.processTypeSignature(argexp.resolvedType as TypeSignature));
                }
            });

            const iidx = this.formatcstrings.length;
            const fstring = new IRLiteralFormatCStringExpression(iidx, fmts);
            this.formatcstrings.push(fstring);

            return fstring;
        } 
        else if(ttag === ExpressionTag.AccessEnvValueExpression) {
            const aevexp = exp as AccessEnvValueExpression;
            const tvar = this.generateTempVarName(); 

            const kbytes = this.processStringBytes(aevexp.resolvedkey as string);
            if(aevexp.opname === "has") {
                this.pushStatement(new IRTempAssignExpressionStatement(tvar, this.processTypeSignature(exp.getType()), new IRAccessEnvHasExpression(kbytes)));
                return new IRAccessTempVariableExpression(tvar);
            }
            else if(aevexp.opname === "get"){
                if(!aevexp.mustdefined) {
                    const hvar = this.generateTempVarName();
                    this.pushStatement(new IRTempAssignExpressionStatement(hvar, new IRNominalTypeSignature("Bool"), new IRAccessEnvHasExpression(kbytes)));
                    this.pushStatement(new IRPreconditionCheckStatement(this.currentFile as string, this.convertSourceInfo(exp.sinfo), undefined, this.registerError(this.currentFile as string, this.convertSourceInfo(exp.sinfo), "runtime"), "env::get", 0, [new IRAccessTempVariableExpression(hvar)]));
                }

                this.pushStatement(new IRTempAssignExpressionStatement(tvar, this.processTypeSignature(exp.getType()), new IRAccessEnvGetExpression(kbytes)));
                return new IRAccessTempVariableExpression(tvar);
            }
            else {
                this.pushStatement(new IRTempAssignExpressionStatement(tvar, this.processTypeSignature(exp.getType()), new IRAccessEnvTryGetExpression(kbytes, this.processTypeSignature(aevexp.optoftype as TypeSignature), this.processTypeSignature(exp.getType()))));
                return new IRAccessTempVariableExpression(tvar);
            }
        }
        else if(ttag === ExpressionTag.TaskAccessIDExpression) {
            const taexp = exp as TaskAccessInfoExpression;
            const tvar = this.generateTempVarName();
            const tvtype = this.processTypeSignature(exp.getType());

            if(taexp.name === "currentID") {
                this.pushStatement(new IRTempAssignExpressionStatement(tvar, tvtype, new IRTaskAccessIDExpression()));
            }
            else {
                this.pushStatement(new IRTempAssignExpressionStatement(tvar, tvtype, new IRTaskAccessParentIDExpression()));
            }

            return new IRAccessTempVariableExpression(tvar);
        }
        else if(ttag === ExpressionTag.AccessNamespaceConstantExpression) {
            const tnsa = exp as AccessNamespaceConstantExpression;
            const rvv = this.assembly.tryReduceConstantExpression(tnsa, this.currentBinds);
            if(rvv !== undefined) {
                return this.flattenExpression(rvv);
            }
            else {
                const flatconstname = `${tnsa.ns.emit()}::${tnsa.name}`;
                return new IRAccessConstantExpression(flatconstname);
            }
        }
        else if(ttag === ExpressionTag.AccessStaticFieldExpression) {
            const tasf = exp as AccessStaticFieldExpression;
            const rvv = this.assembly.tryReduceConstantExpression(tasf, this.currentBinds);
            if(rvv !== undefined) {
                return this.flattenExpression(rvv);
            }
            else {
                const flatfieldname = `${(tasf.resolvedDeclType as TypeSignature).tkeystr}::${tasf.name}`;
                return new IRAccessConstantExpression(flatfieldname);
            }
        }
        else if(ttag === ExpressionTag.AccessEnumExpression) {
            const taee = exp as AccessEnumExpression;
            return new IRAccessEnumExpression(taee.stype.tkeystr, taee.name);
        }
        else if(ttag === ExpressionTag.AccessVariableExpression) {
            const tave = exp as AccessVariableExpression;

            if(tave.isParameter) {
                return new IRAccessParameterVariableExpression(tave.srcname);
            }
            else if(tave.isCaptured) {
                return new IRAccessCapturedVariableExpression(this.processLocalVariableName(tave.srcname));
            }
            else {
                return new IRAccessLocalVariableExpression(this.processLocalVariableName(tave.srcname));
            }
        }
        else if(ttag === ExpressionTag.ConstructorPrimaryExpression) {
            return this.flattenConstructorPrimaryExpression(exp as ConstructorPrimaryExpression);
        }
        else if(ttag === ExpressionTag.ConstructorEListExpression) {
            return this.flattenEListConstructorExpression(exp as ConstructorEListExpression);
        }
        else if(ttag === ExpressionTag.ConstructorLambdaExpression) {
            return this.flattenConstructorLambdaExpression(exp as ConstructorLambdaExpression);
        }
        else if(ttag === ExpressionTag.LambdaInvokeExpression) {
            return this.flattenLambdaInvokeExpression(exp as LambdaInvokeExpression);
        }
        else if(ttag === ExpressionTag.SpecialConstructorExpression) {
            return this.flattenSpecialConstructorExpression(exp as SpecialConstructorExpression);
        }
        else if(ttag === ExpressionTag.CallNamespaceFunctionExpression) {
            return this.flattenCallNamespaceFunctionExpression(exp as CallNamespaceFunctionExpression);
        }
        else if(ttag === ExpressionTag.CallTypeFunctionExpression) {
            return this.flattenCallTypeFunctionExpression(exp as CallTypeFunctionExpression);
        }
        else if(ttag === ExpressionTag.ParseAsTypeExpression) {
            assert(false, `ASMToIRConverter: not implemented -- ${exp.tag}`);
        }
        else if(ttag === ExpressionTag.InterpolateFormatExpression) {
            const ifexp = exp as InterpolateFormatExpression;
            const rtype = this.tproc(ifexp.getType());
            
            const fop = this.makeExpressionSimple(this.flattenExpression(ifexp.fmtString), ifexp.fmtString.getType());
            const fargs: IRSimpleExpression[] = [];
            for(let i = 0; i < ifexp.args.length; i++) {
                const argtype = this.tproc(ifexp.args[i].exp.getType()) as NominalTypeSignature;
                const barg = this.makeExpressionSimple(this.flattenExpression(ifexp.args[i].exp), this.tproc(ifexp.args[i].exp.getType()))
                if(!(argtype.decl instanceof TypedeclTypeDecl)) {
                    fargs.push(barg);
                }
                else {
                    const tdaccess = new IRAccessTypeDeclValueExpression(this.processTypeSignature(argtype), barg);
                    fargs.push(tdaccess);
                }
            }

            let interpop: IRConstructExpression;
            if(ifexp.kind === "string") {
                interpop = new IRInterpolateFormatStringExpression(fop, fargs);
            }
            else if(ifexp.kind === "cstring") {
                interpop = new IRInterpolateFormatCStringExpression(fop, fargs);
            }
            else {
                assert(false, `ASMToIRConverter: Unknown InterpolateFormatExpression kind -- ${ifexp.kind}`);
            }

            //if the result is a CString/String then just emit the format operation
            if(rtype.tkeystr === "CString" || rtype.tkeystr === "String") {
                return interpop;
            }
            else {            
                //else it is a formatted literal and we need to emit multiple ops -- format the string, then run the check, then "construct the type alias"
                assert(false, `ASMToIRConverter: not implemented -- InterpolateFormatExpression with type alias result`);
            }
        }
        else if(ttag === ExpressionTag.PostfixOpExpression) {
            return this.flattenPostfixOp(exp as PostfixOp);
        }
        else if(ttag === ExpressionTag.PrefixNotOpExpression) {
            const pfxnot = exp as PrefixNotOpExpression;
            const eetype = this.tproc(pfxnot.exp.getType()) as NominalTypeSignature;
            const nexp = this.makeExpressionSimple(this.flattenExpression(pfxnot.exp), eetype);
            
            if(!(eetype.decl instanceof TypedeclTypeDecl)) {
                if(nexp instanceof IRPrefixNotOpExpression) {
                    return nexp.exp; //!!e is e
                }
                else if(ASMToIRConverter.isLiteralTrueExpression(nexp)) {
                    return new IRLiteralBoolExpression(false); //do the literal negation
                }
                else if(ASMToIRConverter.isLiteralFalseExpression(nexp)) {
                    return new IRLiteralBoolExpression(true); //do the literal negation
                }
                else {
                    return new IRPrefixNotOpExpression(nexp, this.processTypeSignature(pfxnot.opertype as TypeSignature));
                }
            }
            else {
                //TODO: check for literal true/false and optimize

                const tdaccess = new IRAccessTypeDeclValueExpression(this.processTypeSignature(eetype), nexp);
                const bnotop = new IRPrefixNotOpExpression(tdaccess, this.processTypeSignature(pfxnot.opertype as TypeSignature));
                const notop = (eetype.decl.allInvariants.length !== 0) ? this.makeExpressionImmediate(bnotop, this.tproc(pfxnot.opertype as TypeSignature)) : bnotop;

                if(eetype.decl.allInvariants.length !== 0) {
                    const invchecks = eetype.decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                        return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, notop);
                    });
                
                    this.pushStatements(invchecks);
                }

                return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(eetype), notop);
            }
        }
        else if(ttag === ExpressionTag.PrefixNegateOrPlusOpExpression) {
            const pfxneg = exp as PrefixNegateOrPlusOpExpression;
            const eetype = this.tproc(pfxneg.exp.getType()) as NominalTypeSignature;
            const nexp = this.makeExpressionSimple(this.flattenExpression(pfxneg.exp), eetype);
            
            if(!(eetype.decl instanceof TypedeclTypeDecl)) {
                return pfxneg.op === "-" ? new IRPrefixNegateOpExpression(nexp, this.processTypeSignature(pfxneg.opertype as TypeSignature)) : nexp;
            }
            else {
                const tdaccess = new IRAccessTypeDeclValueExpression(this.processTypeSignature(eetype), nexp);
                const bnsop = pfxneg.op === "-" ? new IRPrefixNegateOpExpression(tdaccess, this.processTypeSignature(pfxneg.opertype as TypeSignature)) : tdaccess;
                const needsImmediate = eetype.decl.allInvariants.length !== 0 || eetype.decl.optsizerng !== undefined;
                const nsop = needsImmediate ? this.makeExpressionImmediate(bnsop, this.tproc(pfxneg.opertype as TypeSignature)) : bnsop;

                if(eetype.decl.allInvariants.length !== 0) {
                    const invchecks = eetype.decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                        return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, nsop);
                    });

                    this.pushStatements(invchecks);
                }

                if(eetype.decl.optsizerng !== undefined) {
                    const mmin = eetype.decl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(eetype.decl.optsizerng.min), eetype), eetype) : undefined;
                    const mmax = eetype.decl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(eetype.decl.optsizerng.max), eetype), eetype) : undefined;
                    this.pushStatement(new IRTypeDeclNumericRangeCheckStatement(this.currentFile as string, this.convertSourceInfo(pfxneg.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(pfxneg.sinfo), "userspec"), mmin, mmax, nsop as IRImmediateExpression));
                }

                return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(eetype), nsop);
            }
        }
        else if(ttag === ExpressionTag.BinAddExpression) {
            const binadd = exp as BinAddExpression;
            const finaltype = this.tproc(binadd.getType()) as NominalTypeSignature;
            const leetype = this.tproc(binadd.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(binadd.rhs.getType()) as NominalTypeSignature;
            
            let [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(binadd.lhs), this.flattenExpression(binadd.rhs), leetype, reetype);

            const opchk = (binadd.opertype as TypeSignature).tkeystr as "Nat" | "Int" | "ChkNat" | "ChkInt" | "Float";
            const optype = this.tproc(binadd.opertype as TypeSignature);
            const iropttype = this.processTypeSignature(optype);

            if(this.needsAddCheck(opchk)) {
                lexp = this.makeExpressionImmediate(lexp, optype);
                rexp = this.makeExpressionImmediate(rexp, optype);
                
                this.pushStatement(new IRErrorAdditionBoundsCheckStatement(this.currentFile as string, this.convertSourceInfo(binadd.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(binadd.sinfo), "arith"), lexp, rexp, opchk));
            }

            if(!(finaltype.decl instanceof TypedeclTypeDecl)) {
                return new IRBinAddExpression(lexp, rexp, iropttype);
            }
            else {
                const baddop = new IRBinAddExpression(lexp, rexp, iropttype);
                const needsImmediate = finaltype.decl.allInvariants.length !== 0 || finaltype.decl.optsizerng !== undefined;
                let addop = needsImmediate ? this.makeExpressionImmediate(baddop, optype) : baddop;

                if(finaltype.decl.allInvariants.length !== 0) {
                    const invchecks = finaltype.decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                        return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, addop);
                    });

                    this.pushStatements(invchecks);
                }

                if(finaltype.decl.optsizerng !== undefined) {
                    const mmin = finaltype.decl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(finaltype.decl.optsizerng.min), finaltype), finaltype) : undefined;
                    const mmax = finaltype.decl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(finaltype.decl.optsizerng.max), finaltype), finaltype) : undefined;
                    this.pushStatement(new IRTypeDeclNumericRangeCheckStatement(this.currentFile as string, this.convertSourceInfo(binadd.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(binadd.sinfo), "userspec"), mmin, mmax, addop as IRImmediateExpression));
                }

                return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(finaltype), addop);
            }
        }
        else if(ttag === ExpressionTag.BinSubExpression) {
            const binsub = exp as BinSubExpression;
            const finaltype = this.tproc(binsub.getType()) as NominalTypeSignature;
            const leetype = this.tproc(binsub.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(binsub.rhs.getType()) as NominalTypeSignature;
            
            let [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(binsub.lhs), this.flattenExpression(binsub.rhs), leetype, reetype);

            const opchk = (binsub.opertype as TypeSignature).tkeystr as "Nat" | "Int" | "ChkNat" | "ChkInt" | "Float";
            const optype = this.tproc(binsub.opertype as TypeSignature);
            const iropttype = this.processTypeSignature(optype);

            if(this.needsSubCheck(opchk)) {
                lexp = this.makeExpressionImmediate(lexp, optype);
                rexp = this.makeExpressionImmediate(rexp, optype);
                this.pushStatement(new IRErrorSubtractionBoundsCheckStatement(this.currentFile as string, this.convertSourceInfo(binsub.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(binsub.sinfo), (opchk === "Nat" || opchk === "ChkNat") ? "runtime" : "arith"), lexp, rexp, opchk));
            }
            
            if(!(finaltype.decl instanceof TypedeclTypeDecl)) {
                return new IRBinSubExpression(lexp, rexp, iropttype);
            }
            else {
                const bsubop = new IRBinSubExpression(lexp, rexp, iropttype);
                const needsImmediate = finaltype.decl.allInvariants.length !== 0 || finaltype.decl.optsizerng !== undefined;
                let subop = needsImmediate ? this.makeExpressionImmediate(bsubop, optype) : bsubop;

                if(finaltype.decl.allInvariants.length !== 0) {
                    const invchecks = finaltype.decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                        return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, subop);
                    });

                    this.pushStatements(invchecks);
                }

                if(finaltype.decl.optsizerng !== undefined) {
                    const mmin = finaltype.decl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(finaltype.decl.optsizerng.min), finaltype), finaltype) : undefined;
                    const mmax = finaltype.decl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(finaltype.decl.optsizerng.max), finaltype), finaltype) : undefined;
                    this.pushStatement(new IRTypeDeclNumericRangeCheckStatement(this.currentFile as string, this.convertSourceInfo(binsub.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(binsub.sinfo), "userspec"), mmin, mmax, subop as IRImmediateExpression));
                }

                return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(finaltype), subop);
            }
        }
        else if(ttag === ExpressionTag.BinMultExpression) {
            const binmult = exp as BinMultExpression;
            const finaltype = this.tproc(binmult.getType()) as NominalTypeSignature;
            const leetype = this.tproc(binmult.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(binmult.rhs.getType()) as NominalTypeSignature;
            
            let [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(binmult.lhs), this.flattenExpression(binmult.rhs), leetype, reetype);

            const opchk = (binmult.opertype as TypeSignature).tkeystr as "Nat" | "Int" | "ChkNat" | "ChkInt" | "Float";
            const optype = this.tproc(binmult.opertype as TypeSignature);
            const iropttype = this.processTypeSignature(optype);

            if(this.needsMultCheck(opchk)) {
                lexp = this.makeExpressionImmediate(lexp, optype);
                rexp = this.makeExpressionImmediate(rexp, optype);
                this.pushStatement(new IRErrorMultiplicationBoundsCheckStatement(this.currentFile as string, this.convertSourceInfo(binmult.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(binmult.sinfo), "arith"), lexp, rexp, opchk));
            }
            
            if(!(finaltype.decl instanceof TypedeclTypeDecl)) {
                return new IRBinMultExpression(lexp, rexp, this.processTypeSignature(binmult.opertype as TypeSignature));
            }
            else {
                const bmultop = new IRBinMultExpression(lexp, rexp, iropttype);
                const needsImmediate = finaltype.decl.allInvariants.length !== 0 || finaltype.decl.optsizerng !== undefined;
                let multop = needsImmediate ? this.makeExpressionImmediate(bmultop, optype) : bmultop;

                if(finaltype.decl.allInvariants.length !== 0) {
                    const invchecks = finaltype.decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                        return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, multop);
                    });

                    this.pushStatements(invchecks);
                }

                if(finaltype.decl.optsizerng !== undefined) {
                    const mmin = finaltype.decl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(finaltype.decl.optsizerng.min), finaltype), finaltype) : undefined;
                    const mmax = finaltype.decl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(finaltype.decl.optsizerng.max), finaltype), finaltype) : undefined;
                    this.pushStatement(new IRTypeDeclNumericRangeCheckStatement(this.currentFile as string, this.convertSourceInfo(binmult.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(binmult.sinfo), "userspec"), mmin, mmax, multop as IRImmediateExpression));
                }

                return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(finaltype), multop);
            }
        }
        else if(ttag === ExpressionTag.BinDivExpression) {
            const bindiv = exp as BinDivExpression;
            const finaltype = this.tproc(bindiv.getType()) as NominalTypeSignature;
            const leetype = this.tproc(bindiv.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(bindiv.rhs.getType()) as NominalTypeSignature;
            
            let [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(bindiv.lhs), this.flattenExpression(bindiv.rhs), leetype, reetype);

            const opchk = (bindiv.opertype as TypeSignature).tkeystr as "Nat" | "Int" | "ChkNat" | "ChkInt" | "Float";
            const optype = this.tproc(bindiv.opertype as TypeSignature);
            const iropttype = this.processTypeSignature(optype);

            if(this.needsDivCheck(bindiv.rhs, opchk)) {
                lexp = this.makeExpressionImmediate(lexp, optype);
                rexp = this.makeExpressionImmediate(rexp, optype);
                this.pushStatement(new IRErrorDivisionByZeroCheckStatement(this.currentFile as string, this.convertSourceInfo(bindiv.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(bindiv.sinfo), "runtime"), lexp, rexp, opchk));
            }
            
            if(!(finaltype.decl instanceof TypedeclTypeDecl)) {
                return new IRBinDivExpression(lexp, rexp, iropttype);
            }
            else {
                const bdivop = new IRBinDivExpression(lexp, rexp, iropttype);
                const needsImmediate = finaltype.decl.allInvariants.length !== 0 || finaltype.decl.optsizerng !== undefined;
                let divop = needsImmediate ? this.makeExpressionImmediate(bdivop, optype) : bdivop;

                if(finaltype.decl.allInvariants.length !== 0) {
                    const invchecks = finaltype.decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                        return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, divop);
                    });

                    this.pushStatements(invchecks);
                }

                if(finaltype.decl.optsizerng !== undefined) {
                    const mmin = finaltype.decl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(finaltype.decl.optsizerng.min), finaltype), finaltype) : undefined;
                    const mmax = finaltype.decl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(finaltype.decl.optsizerng.max), finaltype), finaltype) : undefined;
                    this.pushStatement(new IRTypeDeclNumericRangeCheckStatement(this.currentFile as string, this.convertSourceInfo(bindiv.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(bindiv.sinfo), "userspec"), mmin, mmax, divop as IRImmediateExpression));
                }

                return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(finaltype), divop);
            }
        }
        else if(ttag === ExpressionTag.BinKeyEqExpression) {
            const kkop = exp as BinKeyEqExpression;

            if(kkop.operkind === "lhsnone") {
                const rhs = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                return new IRIsNoneOptionExpression(rhs, this.processTypeSignature(kkop.rhs.getType()));
            }
            else if(kkop.operkind === "rhsnone") {
                const lhs = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                return new IRIsNoneOptionExpression(lhs, this.processTypeSignature(kkop.lhs.getType()));
            }
            else if(kkop.operkind === "lhskeyeqoption") {
                const optexp = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const opttype = this.processTypeSignature(kkop.lhs.getType());
                const valexp = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                const valuetype = this.processTypeSignature(kkop.rhs.getType());

                return new IRIsOptionEqValueExpression(optexp, opttype, valexp, valuetype);
            }
            else if(kkop.operkind === "rhskeyeqoption") {
                const optexp = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                const opttype = this.processTypeSignature(kkop.rhs.getType());
                const valexp = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const valuetype = this.processTypeSignature(kkop.lhs.getType());

                return new IRIsOptionEqValueExpression(optexp, opttype, valexp, valuetype);
            }
            else if(kkop.operkind === "lhskeyeqsome") {
                const someexp = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const sometype = this.processTypeSignature(kkop.lhs.getType());
                const valexp = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                const valuetype = this.processTypeSignature(kkop.rhs.getType());

                return new IRIsSomeEqValueExpression(someexp, sometype, valexp, valuetype);
            }
            else if(kkop.operkind === "rhskeyeqsome") {
                const someexp = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                const sometype = this.processTypeSignature(kkop.rhs.getType());
                const valexp = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const valuetype = this.processTypeSignature(kkop.lhs.getType());

                return new IRIsSomeEqValueExpression(someexp, sometype, valexp, valuetype);
            }
            else {
                const lhs = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const rhs = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));

                return new IRBinKeyEqDirectExpression(lhs, rhs, this.processTypeSignature(kkop.lhs.getType()));
            }
        }
        else if(ttag === ExpressionTag.BinKeyNeqExpression) {
            const kkop = exp as BinKeyNeqExpression;

            if(kkop.operkind === "lhsnone") {
                const rhs = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                return new IRIsNotNoneOptionExpression(rhs, this.processTypeSignature(kkop.rhs.getType()));
            }
            else if(kkop.operkind === "rhsnone") {
                const lhs = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                return new IRIsNotNoneOptionExpression(lhs, this.processTypeSignature(kkop.lhs.getType()));
            }
            else if(kkop.operkind === "lhskeyeqoption") {
                const optexp = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const opttype = this.processTypeSignature(kkop.lhs.getType());
                const valexp = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                const valuetype = this.processTypeSignature(kkop.rhs.getType());

                return new IRIsOptionNeqValueExpression(optexp, opttype, valexp, valuetype);
            }
            else if(kkop.operkind === "rhskeyeqoption") {
                const optexp = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                const opttype = this.processTypeSignature(kkop.rhs.getType());
                const valexp = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const valuetype = this.processTypeSignature(kkop.lhs.getType());

                return new IRIsOptionNeqValueExpression(optexp, opttype, valexp, valuetype);
            }
            else if(kkop.operkind === "lhskeyeqsome") {
                const someexp = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const sometype = this.processTypeSignature(kkop.lhs.getType());
                const valexp = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                const valuetype = this.processTypeSignature(kkop.rhs.getType());

                return new IRIsSomeNeqValueExpression(someexp, sometype, valexp, valuetype);
            }
            else if(kkop.operkind === "rhskeyeqsome") {
                const someexp = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));
                const sometype = this.processTypeSignature(kkop.rhs.getType());
                const valexp = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const valuetype = this.processTypeSignature(kkop.lhs.getType());

                return new IRIsSomeNeqValueExpression(someexp, sometype, valexp, valuetype);
            }
            else {
                const lhs = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
                const rhs = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));

                return new IRBinKeyNeqDirectExpression(lhs, rhs, this.processTypeSignature(kkop.lhs.getType()));
            }
        }
        else if(ttag === ExpressionTag.KeyCompareEqExpression) {
            const kkop = exp as KeyCompareEqExpression;
            
            const lhs = this.makeExpressionSimple(this.flattenExpression(kkop.lhs), this.tproc(kkop.lhs.getType()));
            const rhs = this.makeExpressionSimple(this.flattenExpression(kkop.rhs), this.tproc(kkop.rhs.getType()));

            return new IRBinKeyEqDirectExpression(lhs, rhs, this.processTypeSignature(kkop.ktype));
        }
        else if(ttag === ExpressionTag.KeyCompareLessExpression) {
            const kklop = exp as KeyCompareLessExpression;
            
            const lhs = this.makeExpressionSimple(this.flattenExpression(kklop.lhs), this.tproc(kklop.lhs.getType()));
            const rhs = this.makeExpressionSimple(this.flattenExpression(kklop.rhs), this.tproc(kklop.rhs.getType()));

            return new IRBinKeyLessDirectExpression(lhs, rhs, this.processTypeSignature(kklop.ktype));
        }
        else if(ttag === ExpressionTag.NumericEqExpression) {
            const neqexp = exp as NumericEqExpression;
            const leetype = this.tproc(neqexp.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(neqexp.rhs.getType()) as NominalTypeSignature;
            
            const [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(neqexp.lhs), this.flattenExpression(neqexp.rhs), leetype, reetype);

            return new IRNumericEqExpression(lexp, rexp, this.processTypeSignature(neqexp.opertype as TypeSignature));
        }
        else if(ttag === ExpressionTag.NumericNeqExpression) {
            const nneqexp = exp as NumericNeqExpression;
            const leetype = this.tproc(nneqexp.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(nneqexp.rhs.getType()) as NominalTypeSignature;
            
            const [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(nneqexp.lhs), this.flattenExpression(nneqexp.rhs), leetype, reetype);

            return new IRNumericNeqExpression(lexp, rexp, this.processTypeSignature(nneqexp.opertype as TypeSignature));
        }
        else if(ttag === ExpressionTag.NumericLessExpression) {
            const nless = exp as NumericLessExpression;
            const leetype = this.tproc(nless.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(nless.rhs.getType()) as NominalTypeSignature;
            
            const [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(nless.lhs), this.flattenExpression(nless.rhs), leetype, reetype);

            return new IRNumericLessExpression(lexp, rexp, this.processTypeSignature(nless.opertype as TypeSignature));
        }
        else if(ttag === ExpressionTag.NumericLessEqExpression) {
            const nlesseq = exp as NumericLessEqExpression;
            const leetype = this.tproc(nlesseq.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(nlesseq.rhs.getType()) as NominalTypeSignature;
            
            const [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(nlesseq.lhs), this.flattenExpression(nlesseq.rhs), leetype, reetype);

            return new IRNumericLessEqExpression(lexp, rexp, this.processTypeSignature(nlesseq.opertype as TypeSignature));
        }
        else if(ttag === ExpressionTag.NumericGreaterExpression) {
            const ngreater = exp as NumericGreaterExpression;
            const leetype = this.tproc(ngreater.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(ngreater.rhs.getType()) as NominalTypeSignature;
            
            const [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(ngreater.lhs), this.flattenExpression(ngreater.rhs), leetype, reetype);

            return new IRNumericGreaterExpression(lexp, rexp, this.processTypeSignature(ngreater.opertype as TypeSignature));
        }
        else if(ttag === ExpressionTag.NumericGreaterEqExpression) {
            const ngreatereq = exp as NumericGreaterEqExpression;
            const leetype = this.tproc(ngreatereq.lhs.getType()) as NominalTypeSignature;
            const reetype = this.tproc(ngreatereq.rhs.getType()) as NominalTypeSignature;
            
            const [lexp, rexp] = this.unwrapBinArgs(this.flattenExpression(ngreatereq.lhs), this.flattenExpression(ngreatereq.rhs), leetype, reetype);

            return new IRNumericGreaterEqExpression(lexp, rexp, this.processTypeSignature(ngreatereq.opertype as TypeSignature));
        }
        else if(ttag === ExpressionTag.LogicAndExpression) {
            const landexp = exp as LogicAndExpression;
            const landargs = landexp.exps.map<[IRExpression, IRTypeSignature]>((argexp) => [this.makeExpressionSimple(this.flattenExpression(argexp), this.tproc(argexp.getType()) as NominalTypeSignature), this.processTypeSignature(argexp.getType())]);

            if(landargs.some((a) => ASMToIRConverter.isLiteralFalseExpression(a[0]))) {
                //if one arg was a literal bool then the return must also be a bool type (namely false)
                return new IRLiteralBoolExpression(false);
            }
            else {
                let resbool: IRSimpleExpression;
                const filteredargs = landargs.filter((a) => !ASMToIRConverter.isLiteralTrueExpression(a[0]));
                if(filteredargs.length === 0) {
                    resbool = new IRLiteralBoolExpression(true); //all args were true
                }
                else if(filteredargs.length === 1) {
                    if(filteredargs[0][1].tkeystr === "Bool") {
                        resbool = filteredargs[0][0];
                    }
                    else {
                        resbool = new IRAccessTypeDeclValueExpression(filteredargs[0][1], filteredargs[0][0]);
                    }
                }
                else {
                    const allexps = filteredargs.map((a) => (a[1].tkeystr !== "Bool") ? new IRAccessTypeDeclValueExpression(a[1], a[0]) : a[0]);
                    resbool = new IRLogicAndExpression(allexps);
                }

                if(this.tproc(exp.getType()).tkeystr === "Bool") {
                    return resbool;
                }
                else {
                    const baliastype = this.tproc(exp.getType()) as NominalTypeSignature;
                    const vtype = (baliastype.decl as TypedeclTypeDecl).valuetype;
                    resbool = baliastype.decl.allInvariants.length !== 0 ? this.makeExpressionImmediate(resbool, vtype) : resbool;

                    if(baliastype.decl.allInvariants.length !== 0) {
                        const invchecks = baliastype.decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                            return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, resbool);
                        });
                
                        this.pushStatements(invchecks);
                    }

                    return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(exp.getType()), resbool);
                }
            }
        }
        else if(ttag === ExpressionTag.LogicOrExpression) {
            const lorexp = exp as LogicOrExpression;
            const lorargs = lorexp.exps.map<[IRExpression, IRTypeSignature]>((argexp) => [this.makeExpressionSimple(this.flattenExpression(argexp), this.tproc(argexp.getType()) as NominalTypeSignature), this.processTypeSignature(argexp.getType())]);

            if(lorargs.some((a) => ASMToIRConverter.isLiteralTrueExpression(a[0]))) {
                //if one arg was a literal bool then the return must also be a bool type (namely true)
                return new IRLiteralBoolExpression(true);
            }
            else {
                let resbool: IRSimpleExpression;
                const filteredargs = lorargs.filter((a) => !ASMToIRConverter.isLiteralFalseExpression(a[0]));
                if(filteredargs.length === 0) {
                    resbool = new IRLiteralBoolExpression(false); //all args were false
                }
                else if(filteredargs.length === 1) {
                    if(filteredargs[0][1].tkeystr === "Bool") {
                        resbool = filteredargs[0][0];
                    }
                    else {
                        resbool = new IRAccessTypeDeclValueExpression(filteredargs[0][1], filteredargs[0][0]);
                    }
                }
                else {
                    const allexps = filteredargs.map((a) => (a[1].tkeystr !== "Bool") ? new IRAccessTypeDeclValueExpression(a[1], a[0]) : a[0]);
                    resbool = new IRLogicOrExpression(allexps);
                }

                if(this.tproc(exp.getType()).tkeystr === "Bool") {
                    return resbool;
                }
                else {
                    const baliastype = this.tproc(exp.getType()) as NominalTypeSignature;
                    const vtype = (baliastype.decl as TypedeclTypeDecl).valuetype;
                    resbool = baliastype.decl.allInvariants.length !== 0 ? this.makeExpressionImmediate(resbool, vtype) : resbool;
                    
                    if(baliastype.decl.allInvariants.length !== 0) {
                        const invchecks = baliastype.decl.allInvariants.map<IRTypeDeclInvariantCheckStatement>((invdecl) => {
                            return new IRTypeDeclInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(invdecl.containingtype).tkeystr, invdecl.ii, resbool);
                        });
                
                        this.pushStatements(invchecks);
                    }

                    return new IRConstructSafeTypeDeclExpression(this.processTypeSignature(exp.getType()), resbool);
                }
            }
        }
        else if(ttag === ExpressionTag.HoleExpression) {
            assert(false, `ASMToIRConverter: not implemented -- ${exp.tag}`);
        }
        else if(ttag === ExpressionTag.MapEntryConstructorExpression) {
            const mecexp = exp as MapEntryConstructorExpression;
            const ctype = this.tproc(mecexp.ctype as TypeSignature) as NominalTypeSignature;

            const argktype = this.tproc(mecexp.kexp.getType());
            const argk = this.makeExpressionSimple(this.flattenExpression(mecexp.kexp), argktype);
            const argke = this.makeCoercionExplicitAsNeeded(argk, argktype, ctype.alltermargs[0]);

            const argvtype = this.tproc(mecexp.vexp.getType());
            const argv = this.makeExpressionSimple(this.flattenExpression(mecexp.vexp), argvtype);
            const argkv = this.makeCoercionExplicitAsNeeded(argv, argvtype, ctype.alltermargs[1]);

            return new IRConstructorMapEntryTypeExpression(this.processTypeSignature(ctype), argke, argkv);
        }
        else {
            assert(false, `ASMToIRConverter: Unsupported expression type -- ${exp.tag}`);
        }
    }

    private flattenRefInvoke(exp: CallRefInvokeExpression): IRExpression {
        const rtype = this.tproc(exp.getType()) as NominalTypeSignature;
        const rexp = this.flattenExpression(exp.rcvr);

        const mdecl = exp.resolvedMethodDecl as MethodDecl;
        const mimpl = exp.resolvedMethodImpl || exp.resolvedMethodDecl as MethodDecl;

        const haspreconds = mdecl.preconditions.length > 0;
        const haspostconds = mdecl.postconditions.length > 0;
        const [iname, dname] = (this.currentMonoInvIdMap as Map<number, [string, string]>).get(exp.monoinvid as number) as [string, string];

        const tmapper = TemplateNameMapper.generateTemplateMappingForTypeDecl(this.tproc(exp.resolvedDeclType as TypeSignature) as NominalTypeSignature);
        const imapper = this.generateLocalTemplateMapping(mimpl.terms.map((t) => t.name), exp.terms);
        const fullmapper = TemplateNameMapper.tryMerge(tmapper, imapper);
        const aargs = [rexp, ...this.flattenInvokeArgs(haspreconds, haspostconds, exp.shuffleinfo, mimpl.params, exp.args, exp.resttype, exp.restinfo, fullmapper)];

        //do preconditions as needed
        for(let i = 0; i < mdecl.preconditions.length; ++i) {
            const invdecl = mdecl.preconditions[i];
            this.pushStatement(new IRPreconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), dname, invdecl.ii, aargs));
        } 

        if(!haspostconds) {
            return new IRInvokeSimpleWithImplicitsExpression(iname, aargs, 0, exp.rcvr.srcname, this.processTypeSignature(rtype), IRImplicitInvokeArgPassKind.Ref);
        }
        else {
            const tmppass = this.generateTempVarName();
            this.pushStatement(new IRTempAssignExpressionStatement(tmppass, this.processTypeSignature(rtype), aargs[0]));
            
            const tmpres = this.generateTempVarName();
            this.pushStatement(new IRTempAssignRefInvokeStatement(tmpres, this.processTypeSignature(exp.getType()), exp.rcvr.srcname, this.processTypeSignature(rtype), IRImplicitInvokeArgPassKind.Ref, new IRInvokeSimpleWithImplicitsExpression(iname, aargs, 0, exp.rcvr.srcname, this.processTypeSignature(rtype), IRImplicitInvokeArgPassKind.Ref)));
            
            //do postconditions as needed
            const postargs = [new IRAccessTempVariableExpression(tmpres), new IRAccessTempVariableExpression(tmppass), ...aargs];
            
            for(let i = 0; i < mdecl.postconditions.length; ++i) {
                const invdecl = mdecl.postconditions[i];
                this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), dname, invdecl.ii, postargs));
            } 

            return new IRAccessTempVariableExpression(tmpres);
        }
    }

    private flattenCallRefVariableExpression(exp: CallRefVariableExpression): IRExpression {
        return this.flattenRefInvoke(exp);
    }

    private flattenCallRefThisExpression(exp: CallRefThisExpression): IRExpression {
        return this.flattenRefInvoke(exp);
    }

    private flattenCallRefSelfExpression(exp: CallRefSelfExpression): IRExpression {
        assert(false, "Not Implemented -- checkCallRefSelfExpression");
    }

    private flattenCallTaskActionExpression(exp: CallTaskActionExpression): IRExpression {
        const aimpl = exp.resolvedActionDecl as TaskActionDecl;
        const selfname = "self";

        const haspreconds = aimpl.preconditions.length > 0;
        const haspostconds = aimpl.postconditions.length > 0;
        const [iname, _] = (this.currentMonoInvIdMap as Map<number, [string, string]>).get(exp.monoinvid as number) as [string, string];

        const tmapper = TemplateNameMapper.generateTemplateMappingForTypeDecl(this.tproc(exp.resolvedTaskDecl as TypeSignature) as NominalTypeSignature);
        const aargs = [new IRAccessLocalVariableExpression(selfname), ...this.flattenInvokeArgs(haspreconds, haspostconds, exp.shuffleinfo, aimpl.params, exp.args, exp.resttype, exp.restinfo, tmapper)];

        //do preconditions as needed
        for(let i = 0; i < aimpl.preconditions.length; ++i) {
            const invdecl = aimpl.preconditions[i];
            this.pushStatement(new IRPreconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, aargs));
        } 

        const tmpres = this.generateTempVarName();
        if(!haspostconds) {
            this.pushStatement(new IRTempAssignExpressionStatement(tmpres, this.processTypeSignature(exp.getType()), new IRInvokeTaskActionExpression(iname, aargs)));
        }
        else {
            const oldself = this.generateTempVarName();
            this.pushStatement(new IRTempAssignExpressionStatement(oldself, this.processTypeSignature(exp.resolvedTaskDecl as TypeSignature), aargs[0]));
            
            this.pushStatement(new IRTempAssignExpressionStatement(tmpres, this.processTypeSignature(exp.getType()), new IRInvokeTaskActionExpression(iname, aargs)));
                    
            //do postconditions as needed
            const postargs = [new IRAccessTempVariableExpression(tmpres), new IRAccessTempVariableExpression(oldself), ...aargs];
            for(let i = 0; i < aimpl.postconditions.length; ++i) {
                const invdecl = aimpl.postconditions[i];
                this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, postargs));
            } 
        }

        return new IRAccessTempVariableExpression(tmpres);
    }

    private flattenTaskRunExpression(exp: TaskRunExpression): IRExpression {
        assert(false, "Not Implemented -- instantiateTaskRunExpression");
    }

    private flattenTaskMultiExpression(exp: TaskMultiExpression): IRExpression {
        assert(false, "Not Implemented -- instantiateTaskMultiExpression");
    }

    private flattenTaskDashExpression(exp: TaskDashExpression): IRExpression {
        assert(false, "Not Implemented -- instantiateTaskDashExpression");
    }

    private flattenTaskAllExpression(exp: TaskAllExpression): IRExpression {
        assert(false, "Not Implemented -- instantiateTaskAllExpression");
    }

    private flattenTaskRaceExpression(exp: TaskRaceExpression): IRExpression {
        assert(false, "Not Implemented -- instantiateTaskRaceExpression");
    }

    private flattenAPIInvokeExpression(exp: APIInvokeExpression): IRExpression {
        const adecl = exp.resolvedAPI as APIDecl;

        const haspreconds = adecl.preconditions.length > 0;
        const haspostconds = adecl.postconditions.length > 0;
        const [iname, _] = (this.currentMonoInvIdMap as Map<number, [string, string]>).get(exp.monoinvid as number) as [string, string];

        const imapper = this.generateLocalTemplateMapping(adecl.terms.map((t) => t.name), exp.terms);

        const aargs = exp.args.map((arg, ii) => {
            const pinfo = adecl.params[ii];
            const ftype = this.applyLocalTemplateMapping(pinfo.type, imapper);

            const sexp = this.flattenExpression(arg);
            const argvtype = this.tproc(arg.getType());
            const cexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, argvtype), argvtype, ftype);

            const fexp = (haspreconds || haspostconds) ? this.makeExpressionImmediate(cexp, ftype) : cexp;
            return fexp;
        });

        //do preconditions as needed
        for(let i = 0; i < adecl.preconditions.length; ++i) {
            const invdecl = adecl.preconditions[i];
            this.pushStatement(new IRPreconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, aargs));
        } 
    
        const bname = `${(this.currentNamespaceInstantiation as NamespaceInstantiationInfo).ns.emit()}::${adecl.name}`;
        const bterms = imapper !== undefined ? adecl.terms.map((t) => this.processTypeSignature(imapper.resolveTemplateMapping(new TemplateTypeSignature(exp.sinfo, t.name)))) : [];

        const tmpres = this.generateTempVarName();
        this.pushStatement(new IRTempAssignExpressionStatement(tmpres, this.processTypeSignature(exp.getType()), new IRInvokeCallAgentOrAPIExpression(bname, bterms, iname, aargs, adecl.body instanceof AbstractBodyImplementation)));
            
        //do postconditions as needed
        if(haspostconds) {
            let postargs = [new IRAccessTempVariableExpression(tmpres), ...aargs];

            for(let i = 0; i < adecl.postconditions.length; ++i) {
                const invdecl = adecl.postconditions[i];
                this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, postargs));
            }
        } 

        return new IRAccessTempVariableExpression(tmpres);
    }
    
    private flattenAgentInvokeExpression(exp: AgentInvokeExpression): IRExpression {
        const adecl = exp.resolvedAgent as AgentDecl;

        const haspreconds = adecl.preconditions.length > 0;
        const haspostconds = adecl.postconditions.length > 0;
        const [iname, _] = (this.currentMonoInvIdMap as Map<number, [string, string]>).get(exp.monoinvid as number) as [string, string];
        
        const imapper = this.generateLocalTemplateMapping(adecl.terms.map((t) => t.name), exp.terms);

        const aargs = exp.args.map((arg, ii) => {
            const pinfo = adecl.params[ii];
            const ftype = this.applyLocalTemplateMapping(pinfo.type, imapper);

            const sexp = this.flattenExpression(arg);
            const argvtype = this.tproc(arg.getType());
            const cexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(sexp, argvtype), argvtype, ftype);

            const fexp = (haspreconds || haspostconds) ? this.makeExpressionImmediate(cexp, ftype) : cexp;
            return fexp;
        });

        //do preconditions as needed
        for(let i = 0; i < adecl.preconditions.length; ++i) {
            const invdecl = adecl.preconditions[i];
            this.pushStatement(new IRPreconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, aargs));
        } 
    
        const bname = `${(this.currentNamespaceInstantiation as NamespaceInstantiationInfo).ns.emit()}::${adecl.name}`;
        const bterms = imapper !== undefined ? adecl.terms.map((t) => this.processTypeSignature(imapper.resolveTemplateMapping(new TemplateTypeSignature(exp.sinfo, t.name)))) : [];

        const tmpres = this.generateTempVarName();
        this.pushStatement(new IRTempAssignExpressionStatement(tmpres, this.processTypeSignature(exp.getType()), new IRInvokeCallAgentOrAPIExpression(bname, bterms, iname, aargs, adecl.body instanceof AbstractBodyImplementation)));
            
        //do postconditions as needed
        if(haspostconds) {
            let postargs = [new IRAccessTempVariableExpression(tmpres), ...aargs];

            for(let i = 0; i < adecl.postconditions.length; ++i) {
                const invdecl = adecl.postconditions[i];
                this.pushStatement(new IRPostconditionCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.diagnosticTag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), iname, invdecl.ii, postargs));
            }
        } 

        return new IRAccessTempVariableExpression(tmpres);
    }

    private flattenChkLogicExpression(exp: ChkLogicExpression): IRSimpleExpression {
        if(exp.tag === ChkLogicExpressionTag.ChkLogicBaseExpression) {
            const cle = exp as ChkLogicBaseExpression;

            return this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenExpression(cle.exp), this.tproc(cle.exp.getType())), this.tproc(cle.exp.getType()));
        }
        else {
            const iiexp = exp as ChkLogicImpliesExpression;
            const renv = this.flattenITestGuardSet(iiexp.sinfo, iiexp.lhs);

            if(iiexp.bbinds.length === 0) {
                if(ASMToIRConverter.isLiteralFalseExpression(renv[0])) {
                    return new IRLiteralBoolExpression(true);
                }
                else {
                    this.pushStatementBlock();
                    const rhs = this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenExpression(iiexp.rhs), this.tproc(iiexp.rhs.getType())), this.tproc(iiexp.rhs.getType()));
                    
                    const stmts = this.popStatementBlock();
                    if(stmts.length === 0) {
                        //no statements generated, so just return a simple expression directly
                        return new IRLogicOrExpression([new IRPrefixNotOpExpression(renv[0], this.getSpecialType("Bool")), rhs]);
                    }
                    else {
                        if(ASMToIRConverter.isLiteralTrueExpression(renv[0])) {
                            stmts.forEach((s) => this.pushStatement(s));
                            return rhs;
                        }
                        else {
                            const tvar = this.generateTempVarName();
                            this.pushStatement(new IRChkLogicImpliesShortCircuitStatement(tvar, renv[0], stmts, rhs));
                            return new IRAccessTempVariableExpression(tvar);
                        }
                    }
                }
            }
            else {
                assert(false, "Not implemented -- ChkLogicImpliesExpression with binders");
            }
        }
    }

    private flattenChkLogicExpressionAsReturnStatement(exp: ChkLogicExpression) {
        if(exp.tag !== ChkLogicExpressionTag.ChkLogicBaseExpression) {
            const irval = this.flattenChkLogicExpression(exp as ChkLogicExpression);
            this.pushStatement(new IRReturnValueSimpleStatement(irval));
        }
        else {
            const cle = exp as ChkLogicBaseExpression;

            const oftype = this.tproc(cle.exp.getType());
            if(oftype.tkeystr !== "Bool") {
                const irval = this.coerceToBoolForTest(this.makeExpressionSimple(this.flattenExpression(cle.exp), oftype), oftype);
                this.pushStatement(new IRReturnValueSimpleStatement(irval));
            }
            else {
                const irval = this.flattenExpression(cle.exp);

                if(irval instanceof IRSimpleExpression) {
                    this.pushStatement(new IRReturnValueSimpleStatement(irval));
                }
                else if(irval instanceof IRInvokeDirectExpression) {
                    this.pushStatement(new IRReturnDirectInvokeStatement(irval));
                }
                else if(irval instanceof IRInvokeImplicitsExpression) {
                    this.pushStatement(new IRReturnDirectInvokeImplicitsStatement(irval));
                }
                else {
                    assert(false, "ASMToIRConverter not implemented: unknown flattenChkLogicExpressionAsReturnStatement variant");
                }
            }
        }
    }

    private flattenConditionalValueExpression(exp: ConditionalValueExpression): IRSimpleExpression {
        const renv = this.flattenITestGuardSet(exp.sinfo, exp.guardset);

        if(exp.bbinds.length === 0) {
            if(ASMToIRConverter.isLiteralTrueExpression(renv[0])) {
                return this.makeExpressionSimple(this.flattenExpression(exp.trueValue), this.tproc(exp.trueValue.getType()));
            }
            else if(ASMToIRConverter.isLiteralFalseExpression(renv[0])) {
                return this.makeExpressionSimple(this.flattenExpression(exp.falseValue), this.tproc(exp.falseValue.getType()));
            }
            else {
                this.pushStatementBlock();
                const texp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(this.flattenExpression(exp.trueValue), this.tproc(exp.trueValue.getType())), this.tproc(exp.trueValue.getType()), exp.rtype as TypeSignature);
                const fstmts = this.popStatementBlock();

                this.pushStatementBlock();
                const fexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(this.flattenExpression(exp.falseValue), this.tproc(exp.falseValue.getType())), this.tproc(exp.falseValue.getType()), exp.rtype as TypeSignature);
                const tstmts = this.popStatementBlock();

                if(tstmts.length === 0 && fstmts.length === 0) {
                    //no statements generated, so just return a simple expression directly
                    return new IRLogicSimpleConditionalExpression(renv[0], texp, fexp);
                }
                else {
                    const tvar = this.generateTempVarName();
                    const cbs = new IRLogicConditionalStatement(tvar, this.processTypeSignature(exp.rtype as TypeSignature), renv[0], tstmts, texp, fstmts, fexp);
                
                    this.pushStatement(cbs);
                    return new IRAccessTempVariableExpression(tvar);
                }
            }
        }
        else {
            assert(false, "Not implemented -- ConditionalValueExpression with binders");
        }
    }

    private flattenBaseRValueExpression(exp: Expression): IRExpression {
        const ttag = exp.tag;

        switch (ttag) {
            case ExpressionTag.CallRefVariableExpression: {
                return this.flattenCallRefVariableExpression(exp as CallRefVariableExpression);
            }
            case ExpressionTag.CallRefThisExpression: {
                return this.flattenCallRefThisExpression(exp as CallRefThisExpression);
            }
            case ExpressionTag.CallRefSelfExpression: {
                return this.flattenCallRefSelfExpression(exp as CallRefSelfExpression);
            }
            case ExpressionTag.CallTaskActionExpression: {
                return this.flattenCallTaskActionExpression(exp as CallTaskActionExpression);
            }
            case ExpressionTag.TaskRunExpression: {
                return this.flattenTaskRunExpression(exp as TaskRunExpression);
            }
            case ExpressionTag.TaskMultiExpression: {
                return this.flattenTaskMultiExpression(exp as TaskMultiExpression);
            }
            case ExpressionTag.TaskDashExpression: {
                return this.flattenTaskDashExpression(exp as TaskDashExpression);
            }
            case ExpressionTag.TaskAllExpression: {
                return this.flattenTaskAllExpression(exp as TaskAllExpression);
            }
            case ExpressionTag.TaskRaceExpression: {
                return this.flattenTaskRaceExpression(exp as TaskRaceExpression);
            }
            case ExpressionTag.APIInvokeExpression: {
                return this.flattenAPIInvokeExpression(exp as APIInvokeExpression);
            }
            case ExpressionTag.AgentInvokeExpression: {
                return this.flattenAgentInvokeExpression(exp as AgentInvokeExpression);
            }
            default: {
                return this.flattenExpression(exp);
            }
        }
    }

    private flattenExpressionRHS(exp: RValueExpression): IRExpression {
        const ttag = exp.tag;
        
        if(ttag === RValueExpressionTag.BaseExpression) {
            return this.flattenBaseRValueExpression((exp as BaseRValueExpression).exp);
        }
        else if(ttag === RValueExpressionTag.ShortCircuitAssignRHSExpressionFail) {
            assert(false, "Not Implemented -- checkShortCircuitAssignRHSFailExpression");
        }
        else if(ttag === RValueExpressionTag.ShortCircuitAssignRHSExpressionReturn) {
            assert(false, "Not Implemented -- checkShortCircuitAssignRHSReturnExpression");
        }
        else if(ttag === RValueExpressionTag.ConditionalValueExpression) {
            return this.flattenConditionalValueExpression(exp as ConditionalValueExpression);
        }
        else {
            assert(false, "Unknown RValueExpression kind");
        }
    }

    private flattenEmptyStatement(stmt: EmptyStatement) {
        this.pushStatement(new IRNopStatement());
    }

    private flattenVariableDeclarationStatement(stmt: VariableDeclarationStatement) {
        this.pushStatement(new IRVariableDeclarationStatement(this.processLocalVariableName(stmt.name), this.processTypeSignature(stmt.vtype)));
    }
    
    private flattenVariableMultiDeclarationStatement(stmt: VariableMultiDeclarationStatement) {
        for(let i = 0; i < stmt.decls.length; ++i) {
            const vdecl = stmt.decls[i];
            this.pushStatement(new IRVariableDeclarationStatement(this.processLocalVariableName(vdecl.name), this.processTypeSignature(vdecl.vtype)));
        }
    }

    private flattenVariableInitializationStatement(stmt: VariableInitializationStatement) {
        const irval = this.flattenExpressionRHS(stmt.exp);
        const irvtype = this.processTypeSignature(stmt.actualtype as TypeSignature);

        if(irval instanceof IRSimpleExpression) {
            const iconv = this.makeCoercionExplicitAsNeeded(irval, stmt.exp.rtype as TypeSignature, stmt.actualtype as TypeSignature, );
            this.pushStatement(new IRVariableInitializationStatement(this.processLocalVariableName(stmt.name), irvtype, iconv, stmt.vkind === "let"));
        }
        else if(irval instanceof IRInvokeDirectExpression) {
            if(irvtype.tkeystr === (stmt.exp.rtype as TypeSignature).tkeystr) {
                this.pushStatement(new IRVariableInitializationDirectInvokeStatement(this.processLocalVariableName(stmt.name), irvtype, irval, stmt.vkind === "let"));    
            }
            else {
                const iiexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(irval, stmt.exp.rtype as TypeSignature), stmt.exp.rtype as TypeSignature, stmt.actualtype as TypeSignature);
                this.pushStatement(new IRVariableInitializationStatement(this.processLocalVariableName(stmt.name), irvtype, iiexp, stmt.vkind === "let"));
            }
        }
        else if(irval instanceof IRInvokeImplicitsExpression) {
            if(irvtype.tkeystr === (stmt.exp.rtype as TypeSignature).tkeystr) {
                this.pushStatement(new IRVariableInitializationDirectInvokeWithImplicitStatement(this.processLocalVariableName(stmt.name), irvtype, irval, stmt.vkind === "let"));
            }
            else {
                const iiexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(irval, stmt.exp.rtype as TypeSignature), stmt.exp.rtype as TypeSignature, stmt.actualtype as TypeSignature);
                this.pushStatement(new IRVariableInitializationStatement(this.processLocalVariableName(stmt.name), irvtype, iiexp, stmt.vkind === "let"));
            }
        }
        else if(irval instanceof IRConstructExpression) {
            if(irvtype.tkeystr === (stmt.exp.rtype as TypeSignature).tkeystr) {
                this.pushStatement(new IRVariableInitializationDirectConstructorStatement(this.processLocalVariableName(stmt.name), irvtype, irval, stmt.vkind === "let"));
            }
            else {
                this.pushStatement(new IRVariableInitializationDirectConstructorWithBoxStatement(this.processLocalVariableName(stmt.name), irvtype, this.processTypeSignature(stmt.exp.rtype as TypeSignature) , irval, stmt.vkind === "let"));
            }
        }
        else {
            assert(false, "ASMToIRConverter not implemented: VariableInitializationStatement case not implemented");
        }
    }

    private flattenVariableMultiInitializationStatement(stmt: VariableMultiInitializationStatement) {
       assert(false, "Not Implemented -- flattenVariableMultiInitializationStatement");
    }

    private flattenVariableAssignmentStatement(stmt: VariableAssignmentStatement) {
        const irval = this.flattenExpressionRHS(stmt.exp);

        if(stmt.name === "_") {
            ; //just drop the expression value
        }
        else {
            const irvtype = this.processTypeSignature(stmt.vtype as TypeSignature);

            if(irval instanceof IRSimpleExpression) {
                const iconv = this.makeCoercionExplicitAsNeeded(irval, stmt.exp.rtype as TypeSignature, stmt.vtype as TypeSignature, );
                this.pushStatement(new IRVariableAssignmentStatement(this.processLocalVariableName(stmt.name), irvtype, iconv));
            }
            else if(irval instanceof IRInvokeDirectExpression) {
                if(irvtype.tkeystr === (stmt.exp.rtype as TypeSignature).tkeystr) {
                    this.pushStatement(new IRVariableAssignmentDirectInvokeStatement(this.processLocalVariableName(stmt.name), irvtype, irval));    
                }
                else {
                    const iiexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(irval, stmt.exp.rtype as TypeSignature), stmt.exp.rtype as TypeSignature, stmt.vtype as TypeSignature);
                    this.pushStatement(new IRVariableAssignmentStatement(this.processLocalVariableName(stmt.name), irvtype, iiexp));
                }
            }
            else if(irval instanceof IRInvokeImplicitsExpression) {
                if(irvtype.tkeystr === (stmt.exp.rtype as TypeSignature).tkeystr) {
                    this.pushStatement(new IRVariableAssignmentDirectInvokeWithImplicitStatement(this.processLocalVariableName(stmt.name), irvtype, irval));
                }
                else {
                    const iiexp = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(irval, stmt.exp.rtype as TypeSignature), stmt.exp.rtype as TypeSignature, stmt.vtype as TypeSignature);
                    this.pushStatement(new IRVariableAssignmentStatement(this.processLocalVariableName(stmt.name), irvtype, iiexp));
                }
            }
            else if(irval instanceof IRConstructExpression) {
                if(irvtype.tkeystr === (stmt.exp.rtype as TypeSignature).tkeystr) {
                    this.pushStatement(new IRVariableAssignmentDirectConstructorStatement(this.processLocalVariableName(stmt.name), irvtype, irval));
                }
                else {
                    this.pushStatement(new IRVariableAssignmentDirectConstructorWithBoxStatement(this.processLocalVariableName(stmt.name), irvtype, this.processTypeSignature(stmt.exp.rtype as TypeSignature), irval));
                }
            }
            else {
                assert(false, "ASMToIRConverter not implemented: VariableAssignmentStatement case not implemented");
            }
        }
    }

    private flattenVariableMultiAssignmentStatement(stmt: VariableMultiAssignmentStatement) {
        assert(false, "Not Implemented -- flattenVariableMultiAssignmentStatement");
    }

    private flattenReturnVoidStatement(stmt: ReturnVoidStatement) {
        this.pushStatement(new IRReturnVoidSimpleStatement());
    }

    private flattenReturnSingleStatement(stmt: ReturnSingleStatement) {
        let irval = this.flattenExpressionRHS(stmt.value);

        if(irval instanceof IRSimpleExpression) {
            const frval = this.makeCoercionExplicitAsNeeded(irval, stmt.value.rtype as TypeSignature, this.currentReturnType as TypeSignature);
            this.pushStatement(new IRReturnValueSimpleStatement(frval));
        }
        else if(irval instanceof IRInvokeDirectExpression) {
            if((this.tproc(stmt.value.rtype as TypeSignature)).tkeystr === (this.currentReturnType as TypeSignature).tkeystr) {
                this.pushStatement(new IRReturnDirectInvokeStatement(irval));
            }
            else {
                const sexp = this.makeExpressionSimple(irval, stmt.value.rtype as TypeSignature);
                const frval = this.makeCoercionExplicitAsNeeded(sexp, stmt.value.rtype as TypeSignature, this.currentReturnType as TypeSignature);

                this.pushStatement(new IRReturnValueSimpleStatement(frval));
            }
        }
        else if(irval instanceof IRInvokeImplicitsExpression) {
            if((this.tproc(stmt.value.rtype as TypeSignature)).tkeystr === (this.currentReturnType as TypeSignature).tkeystr) {
                this.pushStatement(new IRReturnDirectInvokeImplicitsStatement(irval));
            }
            else {
                const sexp = this.makeExpressionSimple(irval, stmt.value.rtype as TypeSignature);
                const frval = this.makeCoercionExplicitAsNeeded(sexp, stmt.value.rtype as TypeSignature, this.currentReturnType as TypeSignature);

                this.pushStatement(new IRReturnValueSimpleStatement(frval));
            }
        }
        else if(irval instanceof IRConstructExpression) {
            if((this.tproc(stmt.value.rtype as TypeSignature)).tkeystr === (this.currentReturnType as TypeSignature).tkeystr) {
                this.pushStatement(new IRReturnDirectConstructStatement(irval));
            }
            else {
                this.pushStatement(new IRReturnDirectConstructWithBoxStatement(irval, this.processTypeSignature(stmt.value.rtype as TypeSignature), this.processTypeSignature(this.currentReturnType as TypeSignature)));
            }
        }
        else {
            assert(false, "ASMToIRConverter not implemented: unknown ReturnSingleStatement variant");
        }
    }

    private flattenReturnMultiStatement(stmt: ReturnMultiStatement) {
        assert(false, "Not Implemented -- flattenReturnMultiStatement");
    }

    private flattenIfStatement(stmt: IfStatement): boolean {
        const [texp, ginfos] = this.flattenITestGuardSet(stmt.sinfo, stmt.cond);

        if(stmt.bbinds.length === 0) {
            if(ASMToIRConverter.isLiteralTrueExpression(texp)) {
                return this.flattenBlockStatement(stmt.trueBlock) || stmt.trueBlock.isterminal;
            }
            else if(ASMToIRConverter.isLiteralFalseExpression(texp)) {
                return false;
            }
            else {
                this.pushStatementBlock();
                this.flattenBlockStatement(stmt.trueBlock);
                const tblock = this.popStatementBlock();

                this.pushStatement(new IRSimpleIfStatement(texp, new IRBlockStatement(tblock, [], [])));
                return false;
            }
        }
        else {
            let bindstmts: IRStatement[] = [];
            if(!ASMToIRConverter.isLiteralFalseExpression(texp)) {
                for(let i = 0; i < ginfos.length; ++i) {
                    const bvar = this.processLocalVariableName(stmt.bbinds[i].bname);
                    const btype = stmt.bbinds[i].ttrue as TypeSignature;

                    const [tconv, _] = this.processITestAsConvertFlow(this.tproc(ginfos[i].srctype), ginfos[i].ee, ginfos[i].itest, this.tproc(btype), undefined);
                    bindstmts.push(new IRVariableInitializationStatement(bvar, this.processTypeSignature(btype), tconv as IRSimpleExpression, true));
                }
            }

            if(ASMToIRConverter.isLiteralTrueExpression(texp)) {
                this.pushStatements(bindstmts);
                return this.flattenBlockStatement(stmt.trueBlock) || stmt.trueBlock.isterminal;
            }
            else if(ASMToIRConverter.isLiteralFalseExpression(texp)) {
                return false;
            }
            else {
                this.pushStatementBlock();
                this.pushStatements(bindstmts);
                this.flattenBlockStatement(stmt.trueBlock);
                const tblock = this.popStatementBlock();

                this.pushStatement(new IRSimpleIfStatement(texp, new IRBlockStatement(tblock, [], [])));
                return false;
            }
        }
    }

    private flattenIfElseStatement(stmt: IfElseStatement): boolean {
        const [texp, ginfos] = this.flattenITestGuardSet(stmt.sinfo, stmt.cond);
        
        if(stmt.bbinds.length === 0) {
            if(ASMToIRConverter.isLiteralTrueExpression(texp)) {
                return this.flattenBlockStatement(stmt.trueBlock) || stmt.trueBlock.isterminal;
            }
            else if(ASMToIRConverter.isLiteralFalseExpression(texp)) {
                return this.flattenBlockStatement(stmt.falseBlock) || stmt.falseBlock.isterminal;
            }
            else {
                this.pushStatementBlock();
                const ttrue =this.flattenBlockStatement(stmt.trueBlock);
                const tblock = this.popStatementBlock();

                this.pushStatementBlock();
                const tfalse =this.flattenBlockStatement(stmt.falseBlock);
                const fblock = this.popStatementBlock();

                this.pushStatement(new IRSimpleIfElseStatement(texp, new IRBlockStatement(tblock, [], []), new IRBlockStatement(fblock, [], [])));
                return (ttrue || stmt.trueBlock.isterminal) && (tfalse || stmt.falseBlock.isterminal);
            }
        }
        else {
            let bindstmtstt: IRStatement[] = [];
            let bindstmtsff: IRStatement[] = [];
            if(!ASMToIRConverter.isLiteralTrueExpression(texp) && !ASMToIRConverter.isLiteralFalseExpression(texp)) {
                for(let i = 0; i < ginfos.length; ++i) {
                    const bvar = this.processLocalVariableName(stmt.bbinds[i].bname);
                    const ttype = !ASMToIRConverter.isLiteralFalseExpression(texp) ? this.tproc(stmt.bbinds[i].ttrue as TypeSignature) : undefined;
                    const ftype = !ASMToIRConverter.isLiteralTrueExpression(texp) ? this.tproc(stmt.bbinds[i].tfalse as TypeSignature) : undefined;

                    const [tbind, fbind] = this.processITestAsConvertFlow(this.tproc(ginfos[i].srctype), ginfos[i].ee, ginfos[i].itest, ttype, ftype);
                    if(tbind !== undefined) {
                        bindstmtstt.push(new IRVariableInitializationStatement(bvar, this.processTypeSignature(ttype as TypeSignature), tbind, true));
                    }
                    if(fbind !== undefined) {
                        bindstmtsff.push(new IRVariableInitializationStatement(bvar, this.processTypeSignature(ftype as TypeSignature), fbind, true));
                    }
                }
            }

            if(ASMToIRConverter.isLiteralTrueExpression(texp)) {
                this.pushStatements(bindstmtstt);
                return this.flattenBlockStatement(stmt.trueBlock) || stmt.trueBlock.isterminal;
            }
            else if(ASMToIRConverter.isLiteralFalseExpression(texp)) {
                this.pushStatements(bindstmtsff);
                return this.flattenBlockStatement(stmt.falseBlock) || stmt.falseBlock.isterminal;
            }
            else {
                this.pushStatementBlock();
                this.pushStatements(bindstmtstt);
                const ttrue =this.flattenBlockStatement(stmt.trueBlock);
                const tblock = this.popStatementBlock();

                this.pushStatementBlock();
                this.pushStatements(bindstmtsff);
                const tfalse =this.flattenBlockStatement(stmt.falseBlock);
                const fblock = this.popStatementBlock();

                this.pushStatement(new IRSimpleIfElseStatement(texp, new IRBlockStatement(tblock, [], []), new IRBlockStatement(fblock, [], [])));
                return (ttrue || stmt.trueBlock.isterminal) && (tfalse || stmt.falseBlock.isterminal);
            }
        }
    }

    private flattenIfElifElseStatementHelper(condflow: {cond: Expression, block: BlockStatement}[], elseflow: BlockStatement): boolean {
        if(condflow.length === 0) {
            return this.flattenBlockStatement(elseflow) || elseflow.isterminal;
        }

        const cc = condflow[0].cond;
        const bb = condflow[0].block;

        const texp = this.makeExpressionSimple(this.flattenExpression(cc), this.tproc(cc.getType()));
        if(ASMToIRConverter.isLiteralTrueExpression(texp)) {
            return this.flattenBlockStatement(bb) || bb.isterminal;
        }
        else if(ASMToIRConverter.isLiteralFalseExpression(texp)) {
            return this.flattenIfElifElseStatementHelper(condflow.slice(1), elseflow);
        }
        else {
            this.pushStatementBlock();
            const tblock = this.flattenBlockStatement(bb);
            const block = this.popStatementBlock();

            this.pushStatementBlock();
            const rterm = this.flattenIfElifElseStatementHelper(condflow.slice(1), elseflow);
            const fblock = this.popStatementBlock();

            this.pushStatement(new IRSimpleIfElseStatement(texp, new IRBlockStatement(block, [], []), new IRBlockStatement(fblock, [], [])));
            return (tblock || bb.isterminal) && rterm;
        }
    }

    private flattenIfElifElseStatement(stmt: IfElifElseStatement): boolean {
        return this.flattenIfElifElseStatementHelper(stmt.condflow, stmt.elseflow);
    }

    private flattenSwitchStatement(stmt: SwitchStatement): boolean {
        assert(false, "Not Implemented -- flattenSwitchStatement");
    }

    private flattenMatchStatement(stmt: MatchStatement): boolean {
        const sval = this.makeExpressionImmediate(this.flattenExpression(stmt.sval), this.tproc(stmt.sval.getType()));
        const svaltype = this.processTypeSignature(stmt.sval.getType());
        const implicitfinal = this.processTypeSignature(stmt.implicitFinalType || stmt.sval.getType());
        
        //We need to do some cleanup in the case of template instantiation simplifying something -- making a case always true/false
        let ccflows = stmt.matchflow.map((mf) => {
            if(mf.mtype === undefined) {
                return mf;
            }

            //This assumes that no ops are added to the statment block during flattening -- if that happens then this needs to be cleaned up or a flag set to prevent that from happening
            const top = this.processITestCond_Type(this.tproc(stmt.sval.getType()), sval, this.tproc(mf.mtype), false, false);
            if(!(top instanceof IRLiteralBoolExpression)) {
                return mf;
            }
            else {
                if(top.value) {
                    return {mtype: undefined, value: mf.value};
                }
                else {
                    return undefined; //this case is always false, so remove it from the match
                }
            }
        })
        .filter((mf) => mf !== undefined) as {mtype: TypeSignature | undefined, value: BlockStatement}[];

        const lidx = ccflows.findIndex((f) => f.mtype === undefined);
        if(lidx !== -1 && lidx !== ccflows.length - 1) {
            ccflows = ccflows.slice(0, lidx);
        }

        const flows = ccflows.map((mf) => {
            const mtype = mf.mtype !== undefined ? this.processTypeSignature(mf.mtype) : undefined;

            const bvar = this.processLocalVariableName(stmt.bindervar);
            const ttype = mf.mtype || stmt.implicitFinalType || stmt.sval.getType();
            const bexp = this.processITestConvert_SafeType(this.tproc(stmt.sval.getType()), sval, this.tproc(ttype));
            const bstmt = new IRVariableInitializationStatement(bvar, this.processTypeSignature(ttype), bexp, true);
                
            this.pushStatementBlock();
            this.pushStatement(bstmt);
            this.flattenBlockStatement(mf.value);
            const stmts = this.popStatementBlock();

            return {mtype: mtype, value: new IRBlockStatement(stmts, [], [])};
        });
        if(!stmt.mustExhaustive) {
            flows.push({mtype: undefined, value: new IRBlockStatement([new IRErrorExhaustiveStatement(this.currentFile as string, this.convertSourceInfo(stmt.sinfo), this.registerError(this.currentFile as string, this.convertSourceInfo(stmt.sinfo), "runtime"))], [], [])});
        }

        const allexact = stmt.matchflow.every((f) => {
            if(f.mtype === undefined) {
                return true;
            }

            const mmtype = this.tproc(f.mtype);
            return (mmtype instanceof NominalTypeSignature) && (mmtype.decl instanceof AbstractEntityTypeDecl);
        });

        if(!allexact) {
            this.pushStatement(new IRMatchGeneralStatement(sval, svaltype, stmt.bindervar, flows, implicitfinal));
        }
        else {
            const svtype = this.tproc(stmt.sval.getType());
            if((svtype instanceof NominalTypeSignature) && (svtype.decl instanceof AbstractConceptTypeDecl)) {
                this.pushStatement(new IRMatchExactStatement(sval, svaltype, stmt.bindervar, flows, implicitfinal));
            }
            else {
                const eflow = stmt.matchflow.findIndex((f) => f.mtype === undefined || svtype.tkeystr === this.tproc(f.mtype).tkeystr);
                this.pushStatement(flows[eflow].value);
            }
        }

        return stmt.matchflow.every((mf) => mf.value.isterminal);
    }

    private flattenDispatchPatternStatement(stmt: DispatchPatternStatement): boolean {
        assert(false, "Not Implemented -- flattenDispatchPatternStatement");
    }

    private flattenDispatchTaskStatement(stmt: DispatchTaskStatement): boolean {
        assert(false, "Not Implemented -- flattenDispatchTaskStatement");
    }

    private flattenAbortStatement(stmt: AbortStatement) {
        this.pushStatement(new IRAbortStatement(this.currentFile as string, this.convertSourceInfo(stmt.sinfo), undefined, this.registerError(this.currentFile as string, this.convertSourceInfo(stmt.sinfo), "userspec")));
    }

    private flattenAssertStatement(stmt: AssertStatement) {
        const ircond = this.flattenChkLogicExpression(stmt.cond);
        if(ASMToIRConverter.isLiteralTrueExpression(ircond)) {
            ;//no-op
        }
        else {
            this.pushStatement(new IRAssertStatement(this.currentFile as string, this.convertSourceInfo(stmt.sinfo), undefined, this.registerError(this.currentFile as string, this.convertSourceInfo(stmt.sinfo), "userspec"), ircond));
        }
    }

    private flattenDebugStatement(stmt: DebugStatement) {
        const irval = this.makeExpressionSimple(this.flattenExpression(stmt.value), this.tproc(stmt.value.getType()));
        const irtype = this.processTypeSignature(stmt.value.getType());

        this.pushStatement(new IRDebugStatement(irtype, irval, this.currentFile as string, this.convertSourceInfo(stmt.sinfo)));
    }

    private flattenVoidRefCallStatement(stmt: VoidRefCallStatement) {
        if(stmt.exp instanceof CallNamespaceFunctionExpression) {
            const iiv = this.flattenExpression(stmt.exp);
            this.pushStatement(new IRVoidInvokeStatement(iiv as IRInvokeImplicitsExpression));
        }
        else if(stmt.exp instanceof CallTypeFunctionExpression) {
            const iiv = this.flattenExpression(stmt.exp);
            this.pushStatement(new IRVoidInvokeStatement(iiv as IRInvokeImplicitsExpression));
        }
        else if(stmt.exp instanceof PostfixOp) {
            const iiv = this.flattenExpression(stmt.exp);
            this.pushStatement(new IRVoidInvokeStatement(iiv as IRInvokeImplicitsExpression));
        }
        else if(stmt.exp instanceof CallRefInvokeExpression) {
            let iiv: IRExpression;
            if(stmt.exp.tag === ExpressionTag.CallRefVariableExpression) {
                iiv = this.flattenCallRefVariableExpression(stmt.exp as CallRefVariableExpression);
            }
            else if(stmt.exp.tag === ExpressionTag.CallRefThisExpression) {
                iiv = this.flattenCallRefThisExpression(stmt.exp as CallRefThisExpression);
            }
            else if(stmt.exp.tag === ExpressionTag.CallRefSelfExpression) {
                iiv = this.flattenCallRefSelfExpression(stmt.exp as CallRefSelfExpression);
            }
            else {
                assert(false, "Unexpected CallRefInvokeExpression tag in flattenVoidRefCallStatement");
            }

            this.pushStatement(new IRVoidInvokeStatement(iiv as IRInvokeImplicitsExpression));
        }
        else {
            assert(false, "Not Implemented -- flattenVoidRefCallStatement for other calls");
        }
    }

    private flattenUpdateStatement(stmt: UpdateStatement, root: IRImmediateExpression, isparam: boolean) {
        const utype = this.tproc(stmt.updatetype as TypeSignature) as NominalTypeSignature;

        let svars: {fname: string, fexp: IRSimpleExpression}[] = [];
            
        this.pushStatementBlock();
        for(let i = 0; i < stmt.updates.length; ++i) {
            const update = stmt.updateinfo[i];

            //TODO: later the type checker will flag the binders that are actually used here -- for now dead var elim should get this anyway

            const ftype = this.processTypeSignature(update.fieldtype as TypeSignature);
            const declintype = this.processTypeSignature(update.declin as TypeSignature);
            const bname = `$${update.fieldname}`;
            const lfexp = new IRAccessFieldDirectExpression(this.processTypeSignature(utype), root, declintype, update.fieldname, ftype);
            this.pushStatement(new IRVariableInitializationStatement(bname, ftype, lfexp, true));

            const fexp = stmt.updates.find((ue) => ue[0] === update.fieldname) as [string, Expression];
            const fval = this.flattenExpression(fexp[1]) as IRImmediateExpression;

            svars.push({fname: update.fieldname, fexp: fval});
        }

        const udecl = utype.decl as AbstractEntityTypeDecl;
        const tbinds = this.generateLocalTemplateMapping(udecl.terms.map((t) => t.name), utype.alltermargs);

        let cargs = udecl.saturatedBFieldInfo.map((bfi) => {
            const svar = svars.find((sv) => sv.fname === bfi.name);
            if(svar !== undefined) {
                return svar.fexp;
            }
            else {
                const indecl = tbinds !== undefined ? bfi.containingtype.remapTemplateBindings(tbinds) : bfi.containingtype;
                const ftype = tbinds !== undefined ? bfi.type.remapTemplateBindings(tbinds) : bfi.type;

                return new IRAccessFieldDirectExpression(this.processTypeSignature(utype), root, this.processTypeSignature(indecl), bfi.name, this.processTypeSignature(ftype));
            }
        });

        if(udecl.allInvariants.length !== 0) {
            const oargs = cargs;
            cargs = [];
            for(let i = 0; i < udecl.saturatedBFieldInfo.length; ++i) {
                const bfi = udecl.saturatedBFieldInfo[i];
                const oarg = oargs[i];

                cargs.push(this.makeExpressionImmediate(oarg, tbinds !== undefined ? bfi.type.remapTemplateBindings(tbinds) : bfi.type));
            }

             const invchecks = udecl.allInvariants.map<IREntityInvariantCheckStatement>((invdecl) => {
                const intype = tbinds !== undefined ? invdecl.containingtype.remapTemplateBindings(tbinds) : invdecl.containingtype;
                const targs = cargs.slice(0, invdecl.containingtype.decl.saturatedBFieldInfo.length) as IRImmediateExpression[]
                return new IREntityInvariantCheckStatement(invdecl.file, this.convertSourceInfo(invdecl.sinfo), invdecl.tag, this.registerError(invdecl.file, this.convertSourceInfo(invdecl.sinfo), "userspec"), this.processTypeSignature(intype).tkeystr, invdecl.ii, targs);
            });
                
            this.pushStatements(invchecks);
        }

        if(isparam) {
            this.pushStatement(new IRUpdateParamDirectStatement(stmt.vexp.srcname, this.processTypeSignature(utype), cargs));
        }
        else {
            this.pushStatement(new IRUpdateLocalDirectStatement(stmt.vexp.srcname, this.processTypeSignature(utype), cargs));
        }

        const stmts = this.popStatementBlock();
        this.pushStatement(new IRBlockStatement(stmts, [], []));
    }

    private flattenVarUpdateStatement(stmt: VarUpdateStatement) {
        const vv = this.flattenExpression(stmt.vexp) as IRImmediateExpression;
        
        this.flattenUpdateStatement(stmt, vv, stmt.vexp.isParameter);
    }

    private flattenThisUpdateStatement(stmt: ThisUpdateStatement) {
        const vv = this.flattenExpression(stmt.vexp) as IRImmediateExpression;
        
        this.flattenUpdateStatement(stmt, vv, true);
    }

    private flattenSelfUpdateStatement(stmt: SelfUpdateStatement) {
        assert(false, "Not Implemented -- flattenSelfUpdateStatement");
    }

    private flattenHoleStatement(stmt: HoleStatement) {
        assert(false, "Not Implemented -- flattenHoleStatement");
    }

    private flattenTaskStatusStatement(stmt: TaskStatusStatement) {
        assert(false, "Not Implemented -- flattenTaskStatusStatement");
    }

    private flattenTaskCheckAndHandleTerminationStatement(stmt: TaskCheckAndHandleTerminationStatement) {
        assert(false, "Not Implemented -- flattenTaskCheckAndHandleTerminationStatement");
    }

    private flattenTaskYieldStatement(stmt: TaskYieldStatement) {
        assert(false, "Not Implemented -- flattenTaskYieldStatement");
    }

    private flattenBlockStatement(stmt: BlockStatement): boolean {
        for(let i = 0; i < stmt.statements.length; ++i) {
            const earlyterm = this.flattenStatement(stmt.statements[i]);
            if(earlyterm) {
                return true;
            }
        }

        return false;
    }

    private flattenStatement(stmt: Statement): boolean {
        let terminal = false;

        switch(stmt.tag) {
            case StatementTag.EmptyStatement: {
                this.flattenEmptyStatement(stmt as EmptyStatement);
                break;
            }
            case StatementTag.VariableDeclarationStatement: {
                this.flattenVariableDeclarationStatement(stmt as VariableDeclarationStatement);
                break;
            }
            case StatementTag.VariableMultiDeclarationStatement: {
                this.flattenVariableMultiDeclarationStatement(stmt as VariableMultiDeclarationStatement);
                break;
            }
            case StatementTag.VariableInitializationStatement: {
                this.flattenVariableInitializationStatement(stmt as VariableInitializationStatement);
                break;
            }
            case StatementTag.VariableMultiInitializationStatement: {
                this.flattenVariableMultiInitializationStatement(stmt as VariableMultiInitializationStatement);
                break;
            }
            case StatementTag.VariableAssignmentStatement: {
                this.flattenVariableAssignmentStatement(stmt as VariableAssignmentStatement);
                break;
            }
            case StatementTag.VariableMultiAssignmentStatement: {
                this.flattenVariableMultiAssignmentStatement(stmt as VariableMultiAssignmentStatement);
                break;
            }
            case StatementTag.ReturnVoidStatement: {
                this.flattenReturnVoidStatement(stmt as ReturnVoidStatement);
                break;
            }
            case StatementTag.ReturnSingleStatement: {
                this.flattenReturnSingleStatement(stmt as ReturnSingleStatement);
                break;
            }
            case StatementTag.ReturnMultiStatement: {
                this.flattenReturnMultiStatement(stmt as ReturnMultiStatement);
                break;
            }
            case StatementTag.IfStatement: {
                terminal = this.flattenIfStatement(stmt as IfStatement);
                break;
            }
            case StatementTag.IfElseStatement: {
                terminal = this.flattenIfElseStatement(stmt as IfElseStatement);
                break;
            }
            case StatementTag.IfElifElseStatement: {
                terminal = this.flattenIfElifElseStatement(stmt as IfElifElseStatement);
                break;
            }
            case StatementTag.SwitchStatement: {
                terminal = this.flattenSwitchStatement(stmt as SwitchStatement);
                break;
            }
            case StatementTag.MatchStatement: {
                terminal = this.flattenMatchStatement(stmt as MatchStatement);
                break;
            }
            case StatementTag.DispatchPatternStatement: {
                terminal = this.flattenDispatchPatternStatement(stmt as DispatchPatternStatement);
                break;
            }
            case StatementTag.DispatchTaskStatement: {
                terminal = this.flattenDispatchTaskStatement(stmt as DispatchTaskStatement);
                break;
            }
            case StatementTag.AbortStatement: {
                this.flattenAbortStatement(stmt as AbortStatement);
                break;
            }
            case StatementTag.AssertStatement: {
                this.flattenAssertStatement(stmt as AssertStatement);
                break;
            }
            case StatementTag.DebugStatement: {
                this.flattenDebugStatement(stmt as DebugStatement);
                break;
            }
            case StatementTag.VoidRefCallStatement: {
                this.flattenVoidRefCallStatement(stmt as VoidRefCallStatement);
                break;
            }
            case StatementTag.VarUpdateStatement: {
                this.flattenVarUpdateStatement(stmt as VarUpdateStatement);
                break;
            }
            case StatementTag.ThisUpdateStatement: {
                this.flattenThisUpdateStatement(stmt as ThisUpdateStatement);
                break;
            }
            case StatementTag.SelfUpdateStatement: {
                this.flattenSelfUpdateStatement(stmt as SelfUpdateStatement);
                break;
            }
            case StatementTag.HoleStatement: {
                this.flattenHoleStatement(stmt as HoleStatement);
                break;
            }
            case StatementTag.TaskStatusStatement: {
                this.flattenTaskStatusStatement(stmt as TaskStatusStatement);
                break;
            }
            case StatementTag.TaskCheckAndHandleTerminationStatement: {
                this.flattenTaskCheckAndHandleTerminationStatement(stmt as TaskCheckAndHandleTerminationStatement);
                break;
            }
            case StatementTag.TaskYieldStatement: {
                this.flattenTaskYieldStatement(stmt as TaskYieldStatement);
                break;
            }
            case StatementTag.BlockStatement: {
                this.flattenBlockStatement(stmt as BlockStatement);
                break;
            }
            default: {
                assert(false, `Unknown statement kind -- ${stmt.tag}`);
            }
        }

        return terminal;
    }

    private processBody(body: BodyImplementation, bitbinds: [string, TypeSignature][] | undefined): IRBody {
        if(body instanceof AbstractBodyImplementation) {
            return new IRAbstractBody();
        }
        else if(body instanceof BuiltinBodyImplementation) {
            const bbi = (bitbinds || []).map((bb) => [bb[0], this.processTypeSignature(bb[1])] as [string, IRTypeSignature]);
            return new IRBuiltinBody(body.builtin, bbi);
        }
        else if(body instanceof HoleBodyImplementation) {
            assert(body.samplesfile === undefined, "HoleBodyImplementation with expression not supported in IR yet");
            return new IRHoleBody(body.startline, body.endline, body.hname, body.doccomment, undefined);
        }
        else {
            if(body instanceof ExpressionBodyImplementation) {
                this.pushStatementBlock();
                const eexp = this.flattenExpression(body.exp);

                if(eexp instanceof IRSimpleExpression) {
                    const frval = this.makeCoercionExplicitAsNeeded(eexp, this.tproc(body.exp.getType()), this.currentReturnType as TypeSignature);
                    this.pushStatement(new IRReturnValueSimpleStatement(frval));
                }
                else if(eexp instanceof IRConstructExpression) {
                    if(body.exp.getType().tkeystr === (this.currentReturnType as TypeSignature).tkeystr) {
                       this.pushStatement(new IRReturnDirectConstructStatement(eexp));
                    }
                    else {
                        this.pushStatement(new IRReturnDirectConstructWithBoxStatement(eexp, this.processTypeSignature(body.exp.getType()), this.processTypeSignature(this.currentReturnType as TypeSignature)));
                    }
                }
                else {
                    if(eexp instanceof IRInvokeDirectExpression && this.tproc(body.exp.getType()).tkeystr === (this.currentReturnType as TypeSignature).tkeystr) {
                        this.pushStatement(new IRReturnDirectInvokeStatement(eexp));
                    }
                    else {
                        const sexp = this.makeExpressionSimple(eexp, this.tproc(body.exp.getType()));
                        const frval = this.makeCoercionExplicitAsNeeded(sexp, this.tproc(body.exp.getType()), this.currentReturnType as TypeSignature);

                        this.pushStatement(new IRReturnValueSimpleStatement(frval));
                    }
                }

                const stmts = this.popStatementBlock();
                return new IRStandardBody(stmts);
            }
            else {
                assert(body instanceof StandardBodyImplementation);
            
                this.pushStatementBlock();
                for(let i = 0; i < body.statements.length; ++i) {
                    const earlyterm = this.flattenStatement(body.statements[i]);
                    if(earlyterm) {
                        break;
                    }
                }
                const stmts = this.popStatementBlock();

                return new IRStandardBody(stmts);
            }
        }
    }

    private generateRequiresClauseDecl(req: PreConditionDecl, ikey: string): IRPreConditionDecl {
        this.pushStatementBlock();
        this.flattenChkLogicExpressionAsReturnStatement(req.exp);
        const stmts = this.popStatementBlock();

        return new IRPreConditionDecl(req.file, this.convertSourceInfo(req.sinfo), req.diagnosticTag, ikey, req.ii, req.issoft, stmts);
    }

    private generateEnsuresClauseDecl(req: PostConditionDecl, ikey: string): IRPostConditionDecl {
        this.pushStatementBlock();
        this.flattenChkLogicExpressionAsReturnStatement(req.exp);
        const stmts = this.popStatementBlock();

        return new IRPostConditionDecl(req.file, this.convertSourceInfo(req.sinfo), req.diagnosticTag, ikey, req.ii, req.issoft, stmts);
    }

    private generateMemberFieldDecl(containingtype: NominalTypeSignature, mdecl: MemberFieldDecl): IRMemberFieldDecl {
        const doc = mdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        let defaultinfo: { stmts: IRStatement[], value: IRSimpleExpression, isconst: boolean } | undefined = undefined;
        if(mdecl.defaultValue !== undefined) {
            const crexp = this.assembly.tryReduceConstantExpression(mdecl.defaultValue, this.currentBinds);
        
            this.pushStatementBlock();
            const eexp = this.flattenExpression(mdecl.defaultValue);
            const fexp = this.makeCoercionExplicitAsNeeded(eexp, mdecl.defaultValue.getType(), mdecl.declaredType);
            const stmts = this.popStatementBlock();
            
            defaultinfo = { stmts: stmts, value: fexp, isconst: crexp !== undefined };
        }

        const fkey = `${containingtype.tkeystr}--${mdecl.name}`;
        return new IRMemberFieldDecl(fkey, this.processTypeSignature(containingtype), mdecl.name, this.processTypeSignature(mdecl.declaredType), defaultinfo, docstring, this.processMetaDataTags(mdecl.attributes));
    }

    private generateInvariantClauseDecl(containingtype: NominalTypeSignature, req: InvariantDecl): IRInvariantDecl {
        const encltype = this.processTypeSignature(containingtype);
        
        this.pushStatementBlock();
        this.flattenChkLogicExpressionAsReturnStatement(req.exp);
        const stmts = this.popStatementBlock();

        return new IRInvariantDecl(req.file, this.convertSourceInfo(req.sinfo), req.diagnosticTag, encltype.tkeystr, req.ii, stmts);
    }

    private generateValidateClauseDecl(containingtype: NominalTypeSignature, req: ValidateDecl): IRValidateDecl {
        const encltype = this.processTypeSignature(containingtype);
        
        this.pushStatementBlock();
        this.flattenChkLogicExpressionAsReturnStatement(req.exp);
        const stmts = this.popStatementBlock();

        return new IRValidateDecl(req.file, this.convertSourceInfo(req.sinfo), req.diagnosticTag, encltype.tkeystr, req.ii, stmts);
    }

    private processRecursiveInfo(recursive: RecursiveAnnotation): "recursive" | "recursive?" | undefined {
        if(recursive === "yes") {
            return "recursive";
        }
        else if(recursive === "cond") {
            return "recursive?";
        }
        else {
            return undefined;
        }
    }

    private processMetaDataTags(tags: DeclarationAttibute[]): IRDeclarationMetaTag[] {
        return tags.filter((a) => a.name !== "doc").map<IRDeclarationMetaTag>((mtag) => {
            const tags = mtag.tags.map((tt) => {
                return { enumType: this.processTypeSignature(tt.enumType), tag: tt.tag };
            });

            return new IRDeclarationMetaTag(mtag.name, tags);
        });
    }

    private processAssociationInfo(association: TestAssociation[]): IRTestAssociation[] {
        assert(false, "Not Implemented -- processAssociationInfo");
    }

    private processInvokeParams(params: InvokeParameterDecl[]): IRInvokeParameterDecl[] {
        return params.map<IRInvokeParameterDecl>((p) => {
            let defaultValue: { stmts: IRStatement[], value: IRSimpleExpression } | undefined = undefined;
            if(p.optDefaultValue !== undefined) {
                const crexp = this.assembly.tryReduceConstantExpression(p.optDefaultValue, this.currentBinds);

                if(crexp === undefined) {
                    assert(false, "Not Implemented -- processInvokeParams default value");
                }
            }

            if(!(p.type instanceof LambdaTypeSignature)) {
                return new IRInvokeParameterDecl(p.name, this.processTypeSignature(p.type), p.pkind, undefined, defaultValue);
            }
            else {
                //This is ok since lambda params can only be on an invoke (not on another lambda)
                const ll = (this.currentInvokeInstantation as InvokeInstantiationInfo).lambdaargs.find((li) => li.pname === p.name) as { pname: string, psigkey: string, invtrgt: string };
                const tlambda = new IRLambdaParameterPackTypeSignature(ll.psigkey);
                
                return new IRInvokeParameterDecl(p.name, tlambda, p.pkind, undefined, defaultValue);
            }
        });
    }

    private generateNamespaceFunctionDecl(fdecl: NamespaceFunctionDecl, irasm: IRAssembly) {
        const ikey = (this.currentInvokeInstantation as InvokeInstantiationInfo).newikey;
        const recursive = this.processRecursiveInfo(fdecl.recursive);
        
        const params = this.processInvokeParams(fdecl.params);
        const preconds = fdecl.preconditions.map<IRPreConditionDecl>((pc) => this.generateRequiresClauseDecl(pc, ikey));
        const postconds = fdecl.postconditions.map<IRPostConditionDecl>((ec) => this.generateEnsuresClauseDecl(ec, ikey));

        const doc = fdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const body = this.processBody(fdecl.body, fdecl.terms.map((t) => [t.name, new TemplateTypeSignature(fdecl.sinfo, t.name)] as [string, TypeSignature]));
        const association = (fdecl.tassoc !== undefined) ? this.processAssociationInfo(fdecl.tassoc) : undefined;

        if(fdecl.fkind === "function") {
            irasm.invokes.push(new IRInvokeDecl(ikey, recursive, params, this.processTypeSignature(fdecl.resultType), preconds, postconds, docstring, fdecl.file, this.convertSourceInfo(fdecl.sinfo), body));
        }
        else if(fdecl.fkind === "chktest" || fdecl.fkind === "errtest") {
            irasm.tests.push(new IRTestDecl(ikey, recursive, params, this.processTypeSignature(fdecl.resultType), preconds, postconds, docstring, fdecl.file, this.convertSourceInfo(fdecl.sinfo), fdecl.fkind as "chktest" | "errtest", association, body));
        }
        else {
            irasm.examples.push(new IRExampleDecl(ikey, recursive, params, this.processTypeSignature(fdecl.resultType), preconds, postconds, docstring, fdecl.file, this.convertSourceInfo(fdecl.sinfo), association, body));
        }
    }

    private generateLambdaInvokeDecl(linst: LambdaInstantiationInfo): IRInvokeDecl {
        const recursive = this.processRecursiveInfo(linst.body.recursive);

        const params = [
            new IRInvokeParameterDecl(linst.newikey, new IRLambdaParameterPackTypeSignature(linst.newikey), undefined, "lcapture", undefined) , 
            ...this.processInvokeParams(linst.lsig.params.map((p) => new InvokeParameterDecl(p.name as string, p.type, undefined, p.pkind, p.isRestParam)))
        ];

        return new IRInvokeDecl(linst.newikey, 
            recursive, 
            params, 
            this.processTypeSignature(linst.lsig.resultType), 
            [],
            [], 
            undefined, 
            linst.body.file, 
            this.convertSourceInfo(linst.body.sinfo), 
            this.processBody(linst.body.body, undefined)
        );
    }

    private generateTypeFunctionDecl(fdecl: TypeFunctionDecl, irasm: IRAssembly) {
        const ikey = (this.currentInvokeInstantation as InvokeInstantiationInfo).newikey;
        const recursive = this.processRecursiveInfo(fdecl.recursive);
        
        const params = this.processInvokeParams(fdecl.params);
        const preconds = fdecl.preconditions.map<IRPreConditionDecl>((pc) => this.generateRequiresClauseDecl(pc, ikey));
        const postconds = fdecl.postconditions.map<IRPostConditionDecl>((ec) => this.generateEnsuresClauseDecl(ec, ikey));

        const doc = fdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const body = this.processBody(fdecl.body, undefined);
        irasm.invokes.push(new IRInvokeDecl(ikey, recursive, params, this.processTypeSignature(fdecl.resultType), preconds, postconds, docstring, fdecl.file, this.convertSourceInfo(fdecl.sinfo), body));
    }

    private generateVCallClause(mdecl: MethodDecl, invkid: string, rcvrtype: TypeSignature, encltype: TypeSignature, restype: TypeSignature): IRAtomicStatement[] {
        const hasspecial = mdecl.params.some((p) => p.pkind !== undefined);

        const rrencl = this.tproc(encltype);
        const rrcrvr = this.tproc(rcvrtype);
        let rexp: IRSimpleExpression = new IRAccessParameterVariableExpression("this");
        if(rrencl.tkeystr !== rrcrvr.tkeystr) {
            if(rrcrvr instanceof AbstractConceptTypeDecl) {
                rexp = new IRConvertConceptRepresentationExpression(this.processTypeSignature(rrencl), this.processTypeSignature(rrcrvr), new IRAccessParameterVariableExpression("this"));
            }
            else {
                rexp = new IRUnboxEntityFromConceptRepresentationExpression(this.processTypeSignature(rrencl), this.processTypeSignature(rrcrvr), new IRAccessParameterVariableExpression("this"));
            }
        }

        const aargs = [rexp, ...mdecl.params.map((p) => new IRAccessParameterVariableExpression(p.name))];

        let invkop: IRInvokeExpression;
        if(!hasspecial) {
            invkop = new IRInvokeSimpleExpression(invkid, aargs);
        }
        else {
            const ii = mdecl.params.findIndex((p) => p.pkind !== undefined);
            const ivar = mdecl.params[ii].name;
            const ivartype = this.processTypeSignature(mdecl.params[ii].type);
            const pkind = mdecl.params[ii].pkind as "ref" | "out" | "out?" | "inout";

            invkop = new IRInvokeSimpleWithImplicitsExpression(invkid, aargs, ii + 1, ivar, ivartype, this.convertPassingKind(pkind));
        }

        if(restype.tkeystr === (this.currentReturnType as TypeSignature).tkeystr) {
            if(invkop instanceof IRInvokeSimpleExpression) {
                return [new IRReturnDirectInvokeStatement(invkop as IRInvokeSimpleExpression)];
            }
            else {
                return [new IRReturnDirectInvokeImplicitsStatement(invkop as IRInvokeSimpleWithImplicitsExpression)];
            }
        }
        else {
            const tmpvar = this.generateTempVarName();
            let stash: IRTempAssignStatement;
            if(invkop instanceof IRInvokeSimpleExpression) {
                stash = new IRTempAssignStdInvokeStatement(tmpvar, this.processTypeSignature(restype), invkop as IRInvokeSimpleExpression);
            }
            else {
                const ivvop = invkop as IRInvokeSimpleWithImplicitsExpression;
                stash = new IRTempAssignRefInvokeStatement(tmpvar, this.processTypeSignature(restype), ivvop.ivar, ivvop.ivartype, ivvop.passkind, ivvop);
            }

            const cvv = this.makeCoercionExplicitAsNeeded(new IRAccessTempVariableExpression(tmpvar), restype, this.currentReturnType as TypeSignature);
            return [stash, new IRReturnValueSimpleStatement(cvv)];
        }
    }

    private generateMethodDecl(tdecl: AbstractNominalTypeDecl, rcvr: TypeSignature, mdecl: MethodDecl, irasm: IRAssembly) {
        const ikey = (this.currentInvokeInstantation as InvokeInstantiationInfo).newikey;
        const recursive = this.processRecursiveInfo(mdecl.recursive);

        const implicitname = tdecl instanceof TaskDecl ? "self" : "this";
        const params = [new IRInvokeParameterDecl(implicitname, this.processTypeSignature(rcvr), mdecl.isThisRef ? "ref" : undefined, implicitname, undefined) , ...this.processInvokeParams(mdecl.params)];
        const preconds = mdecl.preconditions.map<IRPreConditionDecl>((pc) => this.generateRequiresClauseDecl(pc, ikey));
        const postconds = mdecl.postconditions.map<IRPostConditionDecl>((ec) => this.generateEnsuresClauseDecl(ec, ikey));

        const doc = mdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const body = this.processBody(mdecl.body, undefined);
        irasm.invokes.push(new IRInvokeDecl(ikey, recursive, params, this.processTypeSignature(mdecl.resultType), preconds, postconds, docstring, mdecl.file, this.convertSourceInfo(mdecl.sinfo), body));
    
        if(mdecl.attributes.find((a) => a.name === "abstract") || mdecl.attributes.find((a) => a.name === "virtual")) {
            const vco = (this.currentNamespaceInstantiation as NamespaceInstantiationInfo).vcallopts.find((v) => v.vkey === ikey);

            if(vco !== undefined) {
                const vkey = vco.vkey + "::_vcall_";
                const opts = vco.ikeys.map((op) => {
                    const stmt = this.generateVCallClause(mdecl, op.ikey, op.rcvrtype, this.tproc(rcvr), op.restype);
                    return { rcvrtype: new IRNominalTypeSignature(op.rcvrtype.tkeystr), impl: stmt }
                });

                const isabstract = mdecl.attributes.find((a) => a.name === "abstract") !== undefined;
                const vvdecl = new IRVInvokeInfo(vco.vkey, recursive, params, this.processTypeSignature(mdecl.resultType), preconds, postconds, docstring, mdecl.file, this.convertSourceInfo(mdecl.sinfo), vkey, isabstract, opts);
                irasm.vcallimpls.push(vvdecl);
            }
        }
    }

    private generateTaskActionDecl(tdecl: AbstractNominalTypeDecl, rcvr: TypeSignature, mdecl: TaskActionDecl, irasm: IRAssembly) {
        const ikey = (this.currentInvokeInstantation as InvokeInstantiationInfo).newikey;

        const params = [new IRInvokeParameterDecl("self", this.processTypeSignature(rcvr), "ref", "self", undefined) , ...this.processInvokeParams(mdecl.params)];
        const preconds = mdecl.preconditions.map<IRPreConditionDecl>((pc) => this.generateRequiresClauseDecl(pc, ikey));
        const postconds = mdecl.postconditions.map<IRPostConditionDecl>((ec) => this.generateEnsuresClauseDecl(ec, ikey));

        const doc = mdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const body = this.processBody(mdecl.body, undefined);
        irasm.taskactions.push(new IRTaskActionDecl(ikey, undefined, params, this.processTypeSignature(mdecl.resultType), preconds, postconds, docstring, mdecl.file, this.convertSourceInfo(mdecl.sinfo), body));
    }

    private generateConstMemberDecl(tdecl: AbstractNominalTypeDecl, cdecl: ConstMemberDecl, typeinst: TypeInstantiationInfo): IRConstantDecl {
        this.extendProcessingContextForExpEval(cdecl.declaredType);
        
        this.pushStatementBlock();
        const irval = this.flattenExpression(cdecl.value);
        
        const doc = cdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;
        
        const expr = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(irval, cdecl.value.getType()), cdecl.value.getType(), cdecl.declaredType);
        const stmts = this.popStatementBlock();

        const flatfieldname = `${typeinst.tkey}::${cdecl.name}`;
        return new IRConstantDecl(flatfieldname, this.processTypeSignature(cdecl.declaredType), stmts, expr, docstring);
    }

    /** Handle the standard set of type functions, methods, and constants **/
    private processNominalTypeInfoStandard(tdecl: AbstractNominalTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly) {
        for(let i = 0; i < tdecl.consts.length; ++i) {
            const cc = tdecl.consts[i];
            const nsd = this.assembly.tryReduceConstantExpression(cc.value, this.currentBinds);
        
            if(nsd === undefined) {
                irasm.constants.push(this.generateConstMemberDecl(tdecl, cc, tinst));
            }
        }

        for(let i = 0; i < tdecl.functions.length; ++i) {
            const ff = tdecl.functions[i];
            const finst = tinst.functionbinds.get(ff.resolvename as string);

            if(finst !== undefined) {
                for(let j = 0; j < finst.length; ++j) {
                    const implicitreturn = ff.params.find((p) => p.pkind !== undefined);

                    this.initCodeInvokeProcessingContext(ff.file, false, ff.resultType, implicitreturn, finst[j]);
                    this.generateTypeFunctionDecl(ff, irasm);
                }
            }
        }

        for(let i = 0; i < tdecl.methods.length; ++i) {
            const mm = tdecl.methods[i];
            const minst = tinst.methodbinds.get(mm.resolvename as string);

            if(minst !== undefined) {
                for(let j = 0; j < minst.length; ++j) {
                    const implicitname = tdecl instanceof TaskDecl ? "self" : "this";
                    const implicitreturn = mm.params.find((p) => p.pkind !== undefined) || (mm.isThisRef ? new InvokeParameterDecl(implicitname, tinst.tsig, undefined, undefined, false)  : undefined);

                    this.initCodeInvokeProcessingContext(mm.file, false, mm.resultType, implicitreturn, minst[j]);
                    this.generateMethodDecl(tdecl, tinst.tsig, mm, irasm);
                }
            }
        }
    }

    private generateEnumTypeDecl(tdecl: EnumTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IREnumTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        const doc = tdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        return new IREnumTypeDecl(tinst.tkey, docstring, tdecl.file, this.convertSourceInfo(tdecl.sinfo), [...tdecl.members]);
    }

    private generateTypedeclTypeDecl(tdecl: TypedeclTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRTypedeclSimpleTypeDecl | IRTypedeclBoundedTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        const doc = tdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const invariants = tdecl.invariants.map<IRInvariantDecl>((inv) => this.generateInvariantClauseDecl(tinst.tsig as NominalTypeSignature, inv));
        const validates = tdecl.validates.map<IRValidateDecl>((val) => this.generateValidateClauseDecl(tinst.tsig as NominalTypeSignature, val));

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const saturatedProvides = tdecl.saturatedProvides.map((sp => this.processTypeSignature(sp)));

        const allInvariants = tdecl.allInvariants.map((inv, jj) => {
            return { containingtype: this.processTypeSignature(inv.containingtype), ii: jj };
        });
        const allValidates = tdecl.allValidates.map((val, jj) => {
            return { containingtype: this.processTypeSignature(val.containingtype), ii: jj };
        });

        if(tdecl.optsizerng === undefined) {
            return new IRTypedeclSimpleTypeDecl(tinst.tkey, invariants, validates, saturatedProvides, allInvariants, allValidates, docstring, this.processMetaDataTags(tdecl.attributes), tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.processTypeSignature(tdecl.valuetype as TypeSignature), (tdecl.valuetype as NominalTypeSignature).decl.isKeyTypeRestricted(), (tdecl.valuetype as NominalTypeSignature).decl.isNumericRestricted());
        }
        else {
            const mmin = tdecl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.min), tdecl.valuetype as NominalTypeSignature), tdecl.valuetype as NominalTypeSignature) : undefined;
            const mmax = tdecl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.max), tdecl.valuetype as NominalTypeSignature), tdecl.valuetype as NominalTypeSignature) : undefined;
                    
            const rngchk = {min: mmin, max: mmax};

            return new IRTypedeclBoundedTypeDecl(tinst.tkey, invariants, validates, saturatedProvides, allInvariants, allValidates, docstring, this.processMetaDataTags(tdecl.attributes), tdecl.file, this.convertSourceInfo(tdecl.sinfo), this.processTypeSignature(tdecl.valuetype as TypeSignature), (tdecl.valuetype as NominalTypeSignature).decl.isKeyTypeRestricted(), (tdecl.valuetype as NominalTypeSignature).decl.isNumericRestricted(), rngchk);
        }
    }

    private generateTypedeclCStringDecl(tdecl: TypedeclTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRTypedeclCStringTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        const doc = tdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const invariants = tdecl.invariants.map<IRInvariantDecl>((inv) => this.generateInvariantClauseDecl(tinst.tsig as NominalTypeSignature, inv));
        const validates = tdecl.validates.map<IRValidateDecl>((val) => this.generateValidateClauseDecl(tinst.tsig as NominalTypeSignature, val));

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const saturatedProvides = tdecl.saturatedProvides.map((sp => this.processTypeSignature(sp)));

        const allInvariants = tdecl.allInvariants.map((inv, jj) => {
            return { containingtype: this.processTypeSignature(inv.containingtype), ii: jj };
        });
        const allValidates = tdecl.allValidates.map((val, jj) => {
            return { containingtype: this.processTypeSignature(val.containingtype), ii: jj };
        });

        let rngchk: {min: IRImmediateExpression | undefined, max: IRImmediateExpression | undefined} | undefined = undefined;
        if(tdecl.optsizerng !== undefined) {
            const mmin = tdecl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.min), tdecl.valuetype as NominalTypeSignature), tdecl.valuetype as NominalTypeSignature) : undefined;
            const mmax = tdecl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.max), tdecl.valuetype as NominalTypeSignature), tdecl.valuetype as NominalTypeSignature) : undefined;
                    
            rngchk = {min: mmin, max: mmax};
        }
        const rechk = tdecl.optofexp !== undefined ? this.flattenExpression(tdecl.optofexp) as IRLiteralCRegexExpression : undefined;

        return new IRTypedeclCStringTypeDecl(tinst.tkey, invariants, validates, saturatedProvides, allInvariants, allValidates, docstring, this.processMetaDataTags(tdecl.attributes), tdecl.file, this.convertSourceInfo(tdecl.sinfo), rngchk, rechk);
    }

    private generateTypedeclStringDecl(tdecl: TypedeclTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRTypedeclStringTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        const doc = tdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const invariants = tdecl.invariants.map<IRInvariantDecl>((inv) => this.generateInvariantClauseDecl(tinst.tsig as NominalTypeSignature, inv));
        const validates = tdecl.validates.map<IRValidateDecl>((val) => this.generateValidateClauseDecl(tinst.tsig as NominalTypeSignature, val));

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const saturatedProvides = tdecl.saturatedProvides.map((sp => this.processTypeSignature(sp)));

        const allInvariants = tdecl.allInvariants.map((inv, jj) => {
            return { containingtype: this.processTypeSignature(inv.containingtype), ii: jj };
        });
        const allValidates = tdecl.allValidates.map((val, jj) => {
            return { containingtype: this.processTypeSignature(val.containingtype), ii: jj };
        });

        let rngchk: {min: IRImmediateExpression | undefined, max: IRImmediateExpression | undefined} | undefined = undefined;
        if(tdecl.optsizerng !== undefined) {
            const mmin = tdecl.optsizerng.min !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.min), tdecl.valuetype as NominalTypeSignature), tdecl.valuetype as NominalTypeSignature) : undefined;
            const mmax = tdecl.optsizerng.max !== undefined ? this.makeExpressionImmediate(this.makeExpressionSimple(this.flattenExpression(tdecl.optsizerng.max), tdecl.valuetype as NominalTypeSignature), tdecl.valuetype as NominalTypeSignature) : undefined;
                    
            rngchk = {min: mmin, max: mmax};
        }
        const rechk = tdecl.optofexp !== undefined ? this.flattenExpression(tdecl.optofexp) as IRLiteralUnicodeRegexExpression : undefined;

        return new IRTypedeclStringTypeDecl(tinst.tkey, invariants, validates, saturatedProvides, allInvariants, allValidates, docstring, this.processMetaDataTags(tdecl.attributes), tdecl.file, this.convertSourceInfo(tdecl.sinfo), rngchk, rechk);
    }

    private generatePrimitiveEntityTypeDecl(tdecl: PrimitiveEntityTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRPrimitiveEntityTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        return new IRPrimitiveEntityTypeDecl(tdecl.name, tdecl.file, this.convertSourceInfo(tdecl.sinfo));
    }

    private generateOkTypeDecl(tdecl: OkTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IROkTypeDecl {
        assert(false, "Not Implemented -- generateOkTypeDecl");
    }

    private generateFailTypeDecl(tdecl: FailTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRFailTypeDecl {
        assert(false, "Not Implemented -- generateFailTypeDecl");
    }

    private generateAPIErrorTypeDecl(tdecl: APIErrorTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRAPIErrorTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);
        
        const saturatedProvides = tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp));
        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const ttype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);

        return new IRAPIErrorTypeDecl(tinst.tkey, saturatedProvides, tdecl.file, this.convertSourceInfo(tdecl.sinfo), ttype);
    }

    private generateAPIRejectedTypeDecl(tdecl: APIRejectedTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRAPIRejectedTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);
        
        const encloption = tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp));
        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const ttype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);

        return new IRAPIRejectedTypeDecl(tinst.tkey, encloption, tdecl.file, this.convertSourceInfo(tdecl.sinfo), ttype);
    }

    private generateAPIDeniedTypeDecl(tdecl: APIDeniedTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRAPIDeniedTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);
        
        const encloption = tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp));
        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const ttype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);

        return new IRAPIDeniedTypeDecl(tinst.tkey, encloption, tdecl.file, this.convertSourceInfo(tdecl.sinfo), ttype);
    }

    private generateAPIDroppedTypeDecl(tdecl: APIDroppedTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRAPIDroppedTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);
        
        const encloption = tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp));
        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const ttype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);

        return new IRAPIDroppedTypeDecl(tinst.tkey, encloption, tdecl.file, this.convertSourceInfo(tdecl.sinfo), ttype);
    }

    private generateAPISuccessTypeDecl(tdecl: APISuccessTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRAPISuccessTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);
        
        const encloption = tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp));
        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const ttype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);

        return new IRAPISuccessTypeDecl(tinst.tkey, encloption, tdecl.file, this.convertSourceInfo(tdecl.sinfo), ttype);
    }

    private generateSomeTypeDecl(tdecl: SomeTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRSomeTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);
        
        const encloption = tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp));
        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const oftype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);

        return new IRSomeTypeDecl(tinst.tkey, encloption, tdecl.file, this.convertSourceInfo(tdecl.sinfo), oftype);
    }

    private generateMapEntryTypeDecl(tdecl: MapEntryTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRMapEntryTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);
        const keytype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);
        const valuetype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[1] as TypeSignature);
        
        return new IRMapEntryTypeDecl(tinst.tkey, tdecl.file, this.convertSourceInfo(tdecl.sinfo), keytype, valuetype);
    }

    private generateListTypeDecl(tdecl: ListTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRListTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);
        const oftype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);

        return new IRListTypeDecl(tinst.tkey, tdecl.file, this.convertSourceInfo(tdecl.sinfo), oftype);
    }

    private generateStackTypeDecl(tdecl: StackTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRStackTypeDecl {
        assert(false, "Not Implemented -- generateStackTypeDecl");
    }

    private generateQueueTypeDecl(tdecl: QueueTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRQueueTypeDecl {
        assert(false, "Not Implemented -- generateQueueTypeDecl");
    }

    private generateSetTypeDecl(tdecl: SetTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRSetTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);
        const oftype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);

        return new IRSetTypeDecl(tinst.tkey, tdecl.file, this.convertSourceInfo(tdecl.sinfo), oftype);
    }

    private generateMapTypeDecl(tdecl: MapTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRMapTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const ktype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0] as TypeSignature);
        const vtype = this.processTypeSignature((this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[1] as TypeSignature);
        
        const medecl = this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "MapEntry") as MapEntryTypeDecl;
        const metdecl = new NominalTypeSignature(tdecl.sinfo, undefined, medecl, [(this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[0], (this.tproc(tinst.tsig) as NominalTypeSignature).alltermargs[1]]);
        const oftype = this.processTypeSignature(metdecl);

        return new IRMapTypeDecl(tinst.tkey, tdecl.file, this.convertSourceInfo(tdecl.sinfo), oftype, ktype, vtype);
    }

    private generateEventListTypeDecl(tdecl: EventListTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IREventListTypeDecl {
        assert(false, "Not Implemented -- generateEventListTypeDecl");
    }

    private generateEntityTypeDecl(tdecl: EntityTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IREntityTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        const doc = tdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        let etag: "std" | "status" | "event" = "std";
        if(tdecl.etag === AdditionalTypeDeclTag.Status) {
            etag = "status";
        }
        if(tdecl.etag === AdditionalTypeDeclTag.Event) {
            etag = "event";
        }

        const fields = tdecl.fields.map<IRMemberFieldDecl>((f) => this.generateMemberFieldDecl(tinst.tsig as NominalTypeSignature, f));

        const invariants = tdecl.invariants.map<IRInvariantDecl>((inv) => this.generateInvariantClauseDecl(tinst.tsig as NominalTypeSignature, inv));
        const validates = tdecl.validates.map<IRValidateDecl>((val) => this.generateValidateClauseDecl(tinst.tsig as NominalTypeSignature, val));

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const bfinfo = tdecl.saturatedBFieldInfo.map((bf) => {
            const bfirt = this.processTypeSignature(bf.containingtype);
            const fkey = `${bfirt.tkeystr}--${bf.name}`;
            return { containingtype: bfirt, fkey: fkey, fname: bf.name, ftype: this.processTypeSignature(bf.type) };
        });

        const allInvariants = tdecl.allInvariants.map((vv) => {
            return { containingtype: this.processTypeSignature(vv.containingtype), ii: vv.ii };
        });
        const allValidates = tdecl.allValidates.map((vv) => {
            return { containingtype: this.processTypeSignature(vv.containingtype), ii: vv.ii };
        });

        return new IREntityTypeDecl(tinst.tkey, 
            invariants,
            validates,
            fields,
            etag,
            tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp)),
            bfinfo,
            allInvariants,
            allValidates,
            docstring,
            this.processMetaDataTags(tdecl.attributes),
            tdecl.file,
            this.convertSourceInfo(tdecl.sinfo)
        );
    }

    private generateLambdaDataDecl(linst: LambdaInstantiationInfo): IRLambdaParameterPackDecl {
        const stdvalues: {vname: string, vtype: IRTypeSignature}[] = linst.capturedVars
            .map((cv) => { return { vname: cv[0], vtype: this.processTypeSignature(cv[1]) }; });

        const lambdavalues: {lname: string, ltypekey: string}[] = linst.capturedLambdas.map((cl) => { return { lname: cl.pname, ltypekey: cl.psigkey }; });

        return new IRLambdaParameterPackDecl(linst.newikey, linst.newikey, stdvalues, lambdavalues);
    }

    private generateOptionTypeDecl(tdecl: OptionTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IROptionTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const irtsig = this.tproc(tinst.tsig) as NominalTypeSignature;
        const oftype = this.processTypeSignature(irtsig.alltermargs[0]);
        
        const somedecl = this.assembly.getCoreNamespace().typedecls.find((td) => td.name === "Some") as SomeTypeDecl;
        const sometype = this.processTypeSignature(new NominalTypeSignature(tinst.tsig.sinfo, undefined, somedecl, [irtsig.alltermargs[0]]));
        
        return new IROptionTypeDecl(tinst.tkey, tdecl.file, this.convertSourceInfo(tdecl.sinfo), oftype, sometype);
    }

    private generateResultTypeDecl(tdecl: ResultTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRResultTypeDecl {
        assert(false, "Not Implemented -- generateResultTypeDecl");
    }

    private generateAPIResultTypeDecl(tdecl: APIResultTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRAPIResultTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const irtsig = this.tproc(tinst.tsig) as NominalTypeSignature;
        const oktype = this.processTypeSignature(irtsig.alltermargs[0]);
        
        const errortype = this.processTypeSignature(new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.getAPIErrorType(), [...irtsig.alltermargs]));
        const rejectedtype = this.processTypeSignature(new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.getAPIRejectedType(), [...irtsig.alltermargs]));
        const deniedtype = this.processTypeSignature(new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.getAPIDeniedType(), [...irtsig.alltermargs]));
        const droppedtype = this.processTypeSignature(new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.getAPIDroppedType(), [...irtsig.alltermargs]));
        const successtype = this.processTypeSignature(new NominalTypeSignature(tdecl.sinfo, undefined, tdecl.getAPISuccessType(), [...irtsig.alltermargs]));

        return new IRAPIResultTypeDecl(tinst.tkey, tdecl.file, this.convertSourceInfo(tdecl.sinfo), oktype, errortype, rejectedtype, deniedtype, droppedtype, successtype);
    }

    private generateConceptTypeDecl(tdecl: ConceptTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRConceptTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        const doc = tdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const fields = tdecl.fields.map<IRMemberFieldDecl>((f) => this.generateMemberFieldDecl(tinst.tsig as NominalTypeSignature, f));

        const invariants = tdecl.invariants.map<IRInvariantDecl>((inv) => this.generateInvariantClauseDecl(tinst.tsig as NominalTypeSignature, inv));
        const validates = tdecl.validates.map<IRValidateDecl>((val) => this.generateValidateClauseDecl(tinst.tsig as NominalTypeSignature, val));

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const bfinfo = tdecl.saturatedBFieldInfo.map((bf) => {
            const bfirt = this.processTypeSignature(bf.containingtype);
            const fkey = `${bfirt.tkeystr}--${bf.name}`;
            return { containingtype: bfirt, fkey: fkey, fname: bf.name, ftype: this.processTypeSignature(bf.type) };
        });

        return new IRConceptTypeDecl(tinst.tkey, 
            invariants,
            validates,
            fields,
            tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp)),
            bfinfo,
            docstring,
            this.processMetaDataTags(tdecl.attributes),
            tdecl.file,
            this.convertSourceInfo(tdecl.sinfo)
        );
    }

    private generateDatatypeMemberEntityTypeDecl(tdecl: DatatypeMemberEntityTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRDatatypeMemberEntityTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        const doc = tdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        let etag: "std" | "status" | "event" = "std";
        if(tdecl.etag === AdditionalTypeDeclTag.Status) {
            etag = "status";
        }
        if(tdecl.etag === AdditionalTypeDeclTag.Event) {
            etag = "event";
        }

        const fields = tdecl.fields.map<IRMemberFieldDecl>((f) => this.generateMemberFieldDecl(tinst.tsig as NominalTypeSignature, f));

        const invariants = tdecl.invariants.map<IRInvariantDecl>((inv) => this.generateInvariantClauseDecl(tinst.tsig as NominalTypeSignature, inv));
        const validates = tdecl.validates.map<IRValidateDecl>((val) => this.generateValidateClauseDecl(tinst.tsig as NominalTypeSignature, val));

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const bfinfo = tdecl.saturatedBFieldInfo.map((bf) => {
            const bfirt = this.processTypeSignature(bf.containingtype);
            const fkey = `${bfirt.tkeystr}--${bf.name}`;
            return { containingtype: bfirt, fkey: fkey, fname: bf.name, ftype: this.processTypeSignature(bf.type) };
        });

        const allInvariants = tdecl.allInvariants.map((vv) => {
            return { containingtype: this.processTypeSignature(vv.containingtype), ii: vv.ii };
        });
        const allValidates = tdecl.allValidates.map((vv) => {
            return { containingtype: this.processTypeSignature(vv.containingtype), ii: vv.ii };
        });

        return new IRDatatypeMemberEntityTypeDecl(tinst.tkey, 
            invariants,
            validates,
            fields,
            etag,
            tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp)),
            bfinfo,
            allInvariants,
            allValidates,
            docstring,
            this.processMetaDataTags(tdecl.attributes),
            tdecl.file,
            this.convertSourceInfo(tdecl.sinfo)
        );
    }

    private generateDatatypeTypeDecl(tdecl: DatatypeTypeDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRDatatypeTypeDecl {
        this.initCodeTypeProcessingContext(tdecl.file, false, tinst);

        const doc = tdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;


        const fields = tdecl.fields.map<IRMemberFieldDecl>((f) => this.generateMemberFieldDecl(tinst.tsig as NominalTypeSignature, f));

        const invariants = tdecl.invariants.map<IRInvariantDecl>((inv) => this.generateInvariantClauseDecl(tinst.tsig as NominalTypeSignature, inv));
        const validates = tdecl.validates.map<IRValidateDecl>((val) => this.generateValidateClauseDecl(tinst.tsig as NominalTypeSignature, val));

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        const bfinfo = tdecl.saturatedBFieldInfo.map((bf) => {
            const bfirt = this.processTypeSignature(bf.containingtype);
            const fkey = `${bfirt.tkeystr}--${bf.name}`;
            return { containingtype: bfirt, fkey: fkey, fname: bf.name, ftype: this.processTypeSignature(bf.type) };
        });

        const assocdecls = tdecl.associatedMemberEntityDecls.map((md) => {
            const tsig = new NominalTypeSignature(md.sinfo, undefined, md, tdecl.terms.map((ta) => new TemplateTypeSignature(md.sinfo, ta.name)));
            return this.processTypeSignature(tsig);
        });

        return new IRDatatypeTypeDecl(tinst.tkey, 
            invariants,
            validates,
            fields,
            tdecl.saturatedProvides.map((sp) => this.processTypeSignature(sp)),
            bfinfo,
            docstring,
            this.processMetaDataTags(tdecl.attributes),
            tdecl.file,
            this.convertSourceInfo(tdecl.sinfo),
            assocdecls
        );
    }

    private processTaskConfiguration(configs: TaskConfiguration): IRTaskConfiguration {
        return new IRTaskConfiguration(configs.timeout, configs.retry, configs.priority);
    }

    private processEnvironmentVariableInformation(envreq: EnvironmentVariableInformation): IREnvironmentVariableInformation {
        assert(envreq.optdefault === undefined, "Default environment values are not implemented yet.");
        
        return new IREnvironmentVariableInformation(envreq.evname, this.processTypeSignature(envreq.evtype), true, undefined);
    }

    private processResourceInformation(resourcereqs: ResourceInformation): IRResourceInformation {
        if(resourcereqs.pathglobs.length === 0) {
            return new IRResourceInformation();
        }
        else {
            assert(false, "Not implemented -- processResourceInformation");
        }
    }

    private generateAPIDecl(adecl: APIDecl, irasm: IRAssembly): IRAPIDecl {
        const ikey = (this.currentInvokeInstantation as InvokeInstantiationInfo).newikey;
        const bitbinds = adecl.terms.map((t) => [t.name, this.processTypeSignature(new TemplateTypeSignature(adecl.sinfo, t.name))] as [string, IRTypeSignature]);
            
        const params = this.processInvokeParams(adecl.params);
        const resultType = this.processTypeSignature(adecl.resultType);
        const eventType = (adecl.eventType !== undefined) ? this.processTypeSignature(adecl.eventType) : undefined;

        const preconds = adecl.preconditions.map<IRPreConditionDecl>((pc) => this.generateRequiresClauseDecl(pc, ikey));
        const postconds = adecl.postconditions.map<IRPostConditionDecl>((ec) => this.generateEnsuresClauseDecl(ec, ikey));

        const configs = this.processTaskConfiguration(adecl.configs);
        const statusinfo = adecl.statusinfo.map((si) => this.processTypeSignature(si));
        const envreqs = adecl.envreqs.map((er) => this.processEnvironmentVariableInformation(er));
        const resourcereqs = this.processResourceInformation(adecl.resourcereqs);

        const doc = adecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const body = this.processBody(adecl.body, []);

        return new IRAPIDecl(
            ikey, 
            bitbinds,
            params, 
            resultType, 
            eventType, 
            preconds, 
            postconds, 
            configs, 
            statusinfo, 
            envreqs, 
            resourcereqs, 
            body, 
            docstring, 
            this.processMetaDataTags(adecl.attributes),
            adecl.file, 
            this.convertSourceInfo(adecl.sinfo)
        );
    }

    private generateAgentDecl(adecl: AgentDecl, irasm: IRAssembly): IRAgentDecl {
        const ikey = (this.currentInvokeInstantation as InvokeInstantiationInfo).newikey;
        const bitbinds = adecl.terms.map((t) => [t.name, this.processTypeSignature(new TemplateTypeSignature(adecl.sinfo, t.name))] as [string, IRTypeSignature]);
        
        const params = this.processInvokeParams(adecl.params);
        const resultType = this.processTypeSignature(adecl.resultType);
        const eventType = (adecl.eventType !== undefined) ? this.processTypeSignature(adecl.eventType) : undefined;

        const preconds = adecl.preconditions.map<IRPreConditionDecl>((pc) => this.generateRequiresClauseDecl(pc, ikey));
        const postconds = adecl.postconditions.map<IRPostConditionDecl>((ec) => this.generateEnsuresClauseDecl(ec, ikey));

        const configs = this.processTaskConfiguration(adecl.configs);
        const statusinfo = adecl.statusinfo.map((si) => this.processTypeSignature(si));
        const envreqs = adecl.envreqs.map((er) => this.processEnvironmentVariableInformation(er));
        const resourcereqs = this.processResourceInformation(adecl.resourcereqs);

        const doc = adecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const body = this.processBody(adecl.body, []);

        return new IRAgentDecl(
            ikey, 
            bitbinds,
            params, 
            resultType, 
            eventType, 
            preconds, 
            postconds, 
            configs, 
            statusinfo, 
            envreqs, 
            resourcereqs, 
            body, 
            docstring, 
            this.processMetaDataTags(adecl.attributes),
            adecl.file, 
            this.convertSourceInfo(adecl.sinfo)
        );
    }

    private generateTaskDecl(tdecl: TaskDecl, tinst: TypeInstantiationInfo, irasm: IRAssembly): IRTaskDecl {
        this.initCodeTypeProcessingContext(tdecl.file, true, tinst);

        const fields = tdecl.fields.map<IRMemberFieldDecl>((f) => this.generateMemberFieldDecl(tinst.tsig as NominalTypeSignature, f));

        const invariants = tdecl.invariants.map<IRInvariantDecl>((inv) => this.generateInvariantClauseDecl(tinst.tsig as NominalTypeSignature, inv));
        const validates = tdecl.validates.map<IRValidateDecl>((val) => this.generateValidateClauseDecl(tinst.tsig as NominalTypeSignature, val));

        const doc = tdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;

        const configs = this.processTaskConfiguration(tdecl.configs);
        const statusinfo = tdecl.statusinfo.map((si) => this.processTypeSignature(si));
        const envreqs = tdecl.envreqs.map((er) => this.processEnvironmentVariableInformation(er));
        const resourcereqs = this.processResourceInformation(tdecl.resourcereqs);

        const eventinfo = tdecl.eventinfo.map((ei) => this.processTypeSignature(ei));

        this.processNominalTypeInfoStandard(tdecl, tinst, irasm);

        for(let i = 0; i < tdecl.actions.length; ++i) {
            const mm = tdecl.actions[i];
            const minst = tinst.taskactionbinds.get(mm.resolvename as string);

            if(minst !== undefined) {
                for(let j = 0; j < minst.length; ++j) {
                    this.initCodeInvokeProcessingContext(mm.file, true, mm.resultType, undefined, minst[j]);
                    this.generateTaskActionDecl(tdecl, tinst.tsig, mm, irasm);
                }
            }
        }

        return new IRTaskDecl(
            tinst.tkey, 
            invariants, 
            validates,
            fields, 
            docstring, 
            this.processMetaDataTags(tdecl.attributes), 
            tdecl.file, 
            this.convertSourceInfo(tdecl.sinfo), 
            configs, 
            statusinfo, 
            envreqs, 
            resourcereqs, 
            eventinfo
        );
    }

    private generateNamespaceConstDecl(ns: FullyQualifiedNamespace, cdecl: NamespaceConstDecl): IRConstantDecl {
        this.extendProcessingContextForExpEval(cdecl.declaredType);

        this.pushStatementBlock();
        const irval = this.flattenExpression(cdecl.value);
        
        const doc = cdecl.attributes.find((a) => a.name === "doc");
        const docstring = (doc !== undefined) ? new IRDeclarationDocString(doc.text as string) :  undefined;
        
        const expr = this.makeCoercionExplicitAsNeeded(this.makeExpressionSimple(irval, this.tproc(cdecl.value.getType())), this.tproc(cdecl.value.getType()), cdecl.declaredType);
        const stmts = this.popStatementBlock();

        const flatconstname = `${ns.emit()}::${cdecl.name}`;
        return new IRConstantDecl(flatconstname, this.processTypeSignature(cdecl.declaredType), stmts, expr, docstring);
    }

    private generateNamespaceTypeDecl(tinst: TypeInstantiationInfo, irasm: IRAssembly, iinfo: NamespaceInstantiationInfo[]) {
        const tt = (tinst.tsig as NominalTypeSignature).decl;
        if(tt instanceof EnumTypeDecl) {
            const edecl = this.generateEnumTypeDecl(tt, tinst, irasm);
            irasm.enums.push(edecl);
            irasm.alltypes.set(edecl.tkey, edecl);
        }
        else if(tt instanceof TypedeclTypeDecl) {
            const oftype = this.processTypeSignature((tt.valuetype as TypeSignature));
            if(oftype.tkeystr === "CString") {
                const csdecl = this.generateTypedeclCStringDecl(tt, tinst, irasm);
                irasm.cstringoftypedecls.push(csdecl);
                irasm.alltypes.set(csdecl.tkey, csdecl);
            }
            else if(oftype.tkeystr === "String") {
                const sdecl = this.generateTypedeclStringDecl(tt, tinst, irasm);
                irasm.stringoftypedecls.push(sdecl);
                irasm.alltypes.set(sdecl.tkey, sdecl);
            }
            else {
                const ttdecl = this.generateTypedeclTypeDecl(tt, tinst, irasm);
                if(ttdecl instanceof IRTypedeclSimpleTypeDecl) {
                    irasm.simpletypedecls.push(ttdecl);
                }
                else {
                    irasm.boundedtypedecls.push(ttdecl);
                }
                irasm.alltypes.set(ttdecl.tkey, ttdecl);
            }
        }
        else if(tt instanceof PrimitiveEntityTypeDecl) {
            const pdecl = this.generatePrimitiveEntityTypeDecl(tt, tinst, irasm);
            irasm.primitives.push(pdecl);
            irasm.alltypes.set(pdecl.tkey, pdecl);
        }
        else if(tt instanceof OkTypeDecl) {
            const okdecl = this.generateOkTypeDecl(tt, tinst, irasm);
            irasm.constructables.push(okdecl);
            irasm.alltypes.set(okdecl.tkey, okdecl);
        }
        else if(tt instanceof FailTypeDecl) {
            const faildecl = this.generateFailTypeDecl(tt, tinst, irasm);
            irasm.constructables.push(faildecl);
            irasm.alltypes.set(faildecl.tkey, faildecl);
        }
        else if(tt instanceof APIErrorTypeDecl) {
            const errdecl = this.generateAPIErrorTypeDecl(tt, tinst, irasm);
            irasm.constructables.push(errdecl);
            irasm.alltypes.set(errdecl.tkey, errdecl);
        }
        else if(tt instanceof APIRejectedTypeDecl) {
            const rejecteddecl = this.generateAPIRejectedTypeDecl(tt, tinst, irasm);
            irasm.constructables.push(rejecteddecl);
            irasm.alltypes.set(rejecteddecl.tkey, rejecteddecl);
        }
        else if(tt instanceof APIDeniedTypeDecl) {
            const denieddecl = this.generateAPIDeniedTypeDecl(tt, tinst, irasm);
            irasm.constructables.push(denieddecl);
            irasm.alltypes.set(denieddecl.tkey, denieddecl);
        }
        else if(tt instanceof APIDroppedTypeDecl) {
            const droppeddecl = this.generateAPIDroppedTypeDecl(tt, tinst, irasm);
            irasm.constructables.push(droppeddecl);
            irasm.alltypes.set(droppeddecl.tkey, droppeddecl);
        }
        else if(tt instanceof APISuccessTypeDecl) {
            const successdecl = this.generateAPISuccessTypeDecl(tt, tinst, irasm);
            irasm.constructables.push(successdecl);
            irasm.alltypes.set(successdecl.tkey, successdecl);
        }
        else if(tt instanceof SomeTypeDecl) {
            const somedecl = this.generateSomeTypeDecl(tt, tinst, irasm);
            irasm.constructables.push(somedecl);
            irasm.alltypes.set(somedecl.tkey, somedecl);
        }
        else if(tt instanceof MapEntryTypeDecl) {
            const mapdecl = this.generateMapEntryTypeDecl(tt, tinst, irasm);
            irasm.constructables.push(mapdecl);
            irasm.alltypes.set(mapdecl.tkey, mapdecl);
        }
        else if(tt instanceof ListTypeDecl) {
            const listdecl = this.generateListTypeDecl(tt, tinst, irasm);
            irasm.collections.push(listdecl);
            irasm.alltypes.set(listdecl.tkey, listdecl);
        }
        else if(tt instanceof StackTypeDecl) {
            const stackdecl = this.generateStackTypeDecl(tt, tinst, irasm);
            irasm.collections.push(stackdecl);
            irasm.alltypes.set(stackdecl.tkey, stackdecl);
        }
        else if(tt instanceof QueueTypeDecl) {
            const queuedecl = this.generateQueueTypeDecl(tt, tinst, irasm);
            irasm.collections.push(queuedecl);
            irasm.alltypes.set(queuedecl.tkey, queuedecl);
        }
        else if(tt instanceof SetTypeDecl) {
            const setdecl = this.generateSetTypeDecl(tt, tinst, irasm);
            irasm.collections.push(setdecl);
            irasm.alltypes.set(setdecl.tkey, setdecl);
        }
        else if(tt instanceof MapTypeDecl) {
            const mapdecl = this.generateMapTypeDecl(tt, tinst, irasm);
            irasm.collections.push(mapdecl);
            irasm.alltypes.set(mapdecl.tkey, mapdecl);
        }
        else if(tt instanceof EventListTypeDecl) {
            const eldecl = this.generateEventListTypeDecl(tt, tinst, irasm);
            irasm.eventlists.push(eldecl);
            irasm.alltypes.set(eldecl.tkey, eldecl);
        }
        else if(tt instanceof EntityTypeDecl) {
            const eedecl = this.generateEntityTypeDecl(tt, tinst, irasm);
            irasm.entities.push(eedecl);
            irasm.alltypes.set(eedecl.tkey, eedecl);
        }
        else if(tt instanceof OptionTypeDecl) {
            const optdecl = this.generateOptionTypeDecl(tt, tinst, irasm);
            irasm.pconcepts.push(optdecl);
            irasm.alltypes.set(optdecl.tkey, optdecl);
        }
        else if(tt instanceof ResultTypeDecl) {
            const resdecl = this.generateResultTypeDecl(tt, tinst, irasm);
            irasm.pconcepts.push(resdecl);
            irasm.alltypes.set(resdecl.tkey, resdecl);
        }
        else if(tt instanceof APIResultTypeDecl) {
            const apidecl = this.generateAPIResultTypeDecl(tt, tinst, irasm);
            irasm.pconcepts.push(apidecl);
            irasm.alltypes.set(apidecl.tkey, apidecl);
        }
        else if(tt instanceof ConceptTypeDecl) {
            const cptdecl = this.generateConceptTypeDecl(tt, tinst, irasm);
            irasm.concepts.push(cptdecl);
            irasm.alltypes.set(cptdecl.tkey, cptdecl);
        }
        else if(tt instanceof DatatypeMemberEntityTypeDecl) {
            const dmdecl = this.generateDatatypeMemberEntityTypeDecl(tt, tinst, irasm);
            irasm.datamembers.push(dmdecl);
            irasm.alltypes.set(dmdecl.tkey, dmdecl);
        }
        else if(tt instanceof DatatypeTypeDecl) {
            const dtdecl = this.generateDatatypeTypeDecl(tt, tinst, irasm);
            irasm.datatypes.push(dtdecl);
            irasm.alltypes.set(dtdecl.tkey, dtdecl);
        }
        else {
            assert(false, "Unknown type decl kind");
        }
    }

    private testEmitEnabled(fdecl: NamespaceFunctionDecl): boolean {
        if(!this.generateTestInfo) {
            return false;
        }

        if(this.testfilefilter === undefined && this.testfilters === undefined) {
            return true;
        }

        let matchfile = false;
        if(this.testfilefilter !== undefined) {
            matchfile = this.testfilefilter.some((ff) => fdecl.file.endsWith(ff));
        }

        let matchfilter = false;
        if(this.testfilters !== undefined) {
            const assoc = fdecl.tassoc;

            matchfilter = assoc !== undefined && this.testfilters.some((tmatch) => assoc.some((asc) => asc.isMatchWith(tmatch)));
        }

        return matchfile || matchfilter;
    }

    private emitNamespaceDeclaration(decl: NamespaceDeclaration, asminstantiation: NamespaceInstantiationInfo, aainsts: NamespaceInstantiationInfo[], irasm: IRAssembly) {
        for(let i = 0; i < decl.subns.length; ++i) {
            const subdecl = decl.subns[i];
            const nsii = aainsts.find((ai) => ai.ns.emit() === subdecl.fullnamespace.emit());
            
            if(nsii !== undefined) {
                this.emitNamespaceDeclaration(decl.subns[i], nsii, aainsts, irasm);
            }
        }

        //don't want subnamespace decls to overwrite the current namespace instantiation
        this.currentNamespaceInstantiation = asminstantiation;
        this.currentLambdaConsMap = asminstantiation.lambdacons;
        this.currentMonoInvIdMap = asminstantiation.monoinvids;

        for(let i = 0; i < decl.consts.length; ++i) {
            const ntcd = this.assembly.tryReduceConstantExpression(decl.consts[i].value, undefined);
            
            if(ntcd === undefined) {
                irasm.constants.push(this.generateNamespaceConstDecl(decl.fullnamespace, decl.consts[i]));
            }
        }

        const llist = [...asminstantiation.lambdas.values()].sort((a, b) => a.newikey.localeCompare(b.newikey));
        for(let i = 0; i < llist.length; ++i) {
            const linst = llist[i];
            irasm.lpacksigs.push(new IRLambdaParameterPackTypeSignature(linst.newikey));

            const implicitreturn = linst.lsig.params.find((p) => p.pkind !== undefined);
            this.initCodeLambdaProcessingContext(linst.body.file, linst.lsig.resultType, implicitreturn, linst);

            const ldecl = this.generateLambdaDataDecl(linst);
            irasm.alllambdas.set(ldecl.tkeystr, ldecl);
                    
            const linv = this.generateLambdaInvokeDecl(linst);
            irasm.invokes.push(linv);
        }

        for(let i = 0; i < decl.functions.length; ++i) {
            const finst = asminstantiation.functionbinds.get(decl.functions[i].resolvename as string);
            const fdecl = decl.functions[i];
                    
            if(finst !== undefined && (decl.functions[i].fkind === "function" || this.testEmitEnabled(decl.functions[i]))) {
                for(let j = 0; j < finst.length; ++j) {
                    const implicitreturn = fdecl.params.find((p) => p.pkind !== undefined);

                    this.initCodeInvokeProcessingContext(fdecl.file, false, fdecl.resultType, implicitreturn, finst[j]);
                    this.generateNamespaceFunctionDecl(fdecl, irasm);
                }
            }
        }
        
        for(let i = 0; i < decl.typedecls.length; ++i) {
            const tinst = asminstantiation.typebinds.get(decl.typedecls[i].name);
            if(tinst !== undefined) {
                for(let j = 0; j < tinst.length; ++j) {
                    this.generateNamespaceTypeDecl(tinst[j], irasm, aainsts);
                }
            }

            //handle nested types as special case here
            if(decl.typedecls[i] instanceof ResultTypeDecl) {
                const rdecl = decl.typedecls[i] as ResultTypeDecl;

                const okinst = asminstantiation.typebinds.get(rdecl.getOkType().name);
                if(okinst !== undefined) {
                    for(let j = 0; j < okinst.length; ++j) {
                        this.generateNamespaceTypeDecl(okinst[j], irasm, aainsts);
                    }
                }
                const failinst = asminstantiation.typebinds.get(rdecl.getFailType().name);
                if(failinst !== undefined) {
                    for(let j = 0; j < failinst.length; ++j) {
                        this.generateNamespaceTypeDecl(failinst[j], irasm, aainsts);
                    }
                }
            }
            if(decl.typedecls[i] instanceof APIResultTypeDecl) {
                const apirdecl = decl.typedecls[i] as APIResultTypeDecl;

                const errinst = asminstantiation.typebinds.get(apirdecl.getAPIErrorType().name);
                if(errinst !== undefined) {
                    for(let j = 0; j < errinst.length; ++j) {
                        this.generateNamespaceTypeDecl(errinst[j], irasm, aainsts);
                    }
                }
                const rejectedinst = asminstantiation.typebinds.get(apirdecl.getAPIRejectedType().name);
                if(rejectedinst !== undefined) {
                    for(let j = 0; j < rejectedinst.length; ++j) {
                        this.generateNamespaceTypeDecl(rejectedinst[j], irasm, aainsts);
                    }
                }
                const deniedinst = asminstantiation.typebinds.get(apirdecl.getAPIDeniedType().name);
                if(deniedinst !== undefined) {
                    for(let j = 0; j < deniedinst.length; ++j) {
                        this.generateNamespaceTypeDecl(deniedinst[j], irasm, aainsts);
                    }
                }
                const droppedinst = asminstantiation.typebinds.get(apirdecl.getAPIDroppedType().name);
                if(droppedinst !== undefined) {
                    for(let j = 0; j < droppedinst.length; ++j) {
                        this.generateNamespaceTypeDecl(droppedinst[j], irasm, aainsts);
                    }
                }
                const successinst = asminstantiation.typebinds.get(apirdecl.getAPISuccessType().name);
                if(successinst !== undefined) {
                    for(let j = 0; j < successinst.length; ++j) {
                        this.generateNamespaceTypeDecl(successinst[j], irasm, aainsts);
                    }
                }
            }
        }

        //apis
        for(let i = 0; i < decl.apis.length; ++i) {
            const ainsts = (asminstantiation.apiagentbinds.get(decl.apis[i].name) as InvokeInstantiationInfo[]);
            const adecl = decl.apis[i];

            if(ainsts !== undefined) {
                for(let j = 0; j < ainsts.length; ++j) {
                    this.initCodeInvokeProcessingContext(adecl.file, true, adecl.resultType, undefined, ainsts[j]);
                    irasm.apis.push(this.generateAPIDecl(adecl, irasm));
                }
            }
        }

        //agents
        for(let i = 0; i < decl.agents.length; ++i) {
            const ainsts = (asminstantiation.apiagentbinds.get(decl.agents[i].name) as InvokeInstantiationInfo[]);
            const adecl = decl.agents[i];

            if(ainsts !== undefined) {
                for(let j = 0; j < ainsts.length; ++j) {
                    this.initCodeInvokeProcessingContext(adecl.file, true, adecl.resultType, undefined, ainsts[j]);
                    irasm.agents.push(this.generateAgentDecl(adecl, irasm));
                }
            }
        }

        //tasks
        for(let i = 0; i < decl.tasks.length; ++i) {
            const tinsts = (asminstantiation.typebinds.get(decl.tasks[i].name) as TypeInstantiationInfo[]);
            if(tinsts !== undefined) {
                for(let j = 0; j < tinsts.length; ++j) {
                    irasm.tasks.push(this.generateTaskDecl(decl.tasks[i], tinsts[j], irasm));
                }
            }
        }

        this.currentNamespaceInstantiation = undefined;
    }

    static generateIR(assembly: Assembly, asminstantiation: NamespaceInstantiationInfo[], testfilefilter: string[] | undefined): IRAssembly {
        const emitter = new ASMToIRConverter(assembly, testfilefilter !== undefined, testfilefilter, undefined);
        
        const code = assembly.code.map((cf) => new IRCodeFileInfo(cf.srcpath, cf.filename, cf.contents));
        const irasm = new IRAssembly(code, assembly.macrodefs);

        //emit each of the assemblies
        for(let i = 0; i < assembly.toplevelNamespaces.length; ++i) {
            const nsdecl = assembly.toplevelNamespaces[i];
            const nsii = asminstantiation.find((ai) => ai.ns.emit() === nsdecl.fullnamespace.emit());

            if(nsii !== undefined) {
                emitter.emitNamespaceDeclaration(nsdecl, nsii, asminstantiation, irasm);
            }
        }

        irasm.elists.push(...emitter.elists);

        irasm.cregexps.push(...emitter.cregexs.values());
        irasm.uregexps.push(...emitter.uregexs.values());

        irasm.formats.push(...emitter.formats);

        irasm.formatcstrings.push(...emitter.formatcstrings);
        irasm.formatstrings.push(...emitter.formatstrings);

        irasm.computeSubtypeInfo();
        irasm.computeTypeDependencyInfo();

        return irasm;
    }
}

export {
    ASMToIRConverter
};
