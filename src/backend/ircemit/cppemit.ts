import { TransformCPPNameManager } from "./namemgr.js";
import { FieldOffsetInfo, LayoutTag, LIST_T_INLINE_CAPACITY, LIST_T_LEAF_CAPACITY, TypeInfo, TypeInfoManager } from "./typeinfomgr.js";

import { MAX_SAFE_INT, MAX_SAFE_NAT, MIN_SAFE_INT } from "../../frontend/assembly.js";
import { IRExpression, IRExpressionTag, IRLiteralChkIntExpression, IRLiteralChkNatExpression, IRLiteralBoolExpression, IRLiteralByteExpression, IRLiteralCCharExpression, IRLiteralComplexExpression, IRLiteralCRegexExpression, IRLiteralDeltaDateTimeExpression, IRLiteralDeltaISOTimeStampExpression, IRLiteralDeltaLogicalTimeExpression, IRLiteralDeltaSecondsExpression, IRLiteralFloatExpression, IRLiteralIntExpression, IRLiteralISOTimeStampExpression, IRLiteralLogicalTimeExpression, IRLiteralNatExpression, IRLiteralPlainDateExpression, IRLiteralPlainTimeExpression, IRLiteralSHAContentHashExpression, IRLiteralStringExpression, IRLiteralTAITimeExpression, IRLiteralTZDateTimeExpression, IRLiteralUnicodeCharExpression, IRLiteralUnicodeRegexExpression, IRLiteralUUIDv4Expression, IRLiteralUUIDv7Expression, IRLiteralExpression, IRImmediateExpression, IRLiteralTypedExpression, IRLiteralTypedCStringExpression, IRAccessEnvHasExpression, IRAccessEnvGetExpression, IRAccessEnvTryGetExpression, IRAccessConstantExpression, IRAccessParameterVariableExpression, IRAccessLocalVariableExpression, IRAccessCapturedVariableExpression, IRAccessEnumExpression, IRAccessTempVariableExpression, IRSimpleExpression, IRAtomicStatement, IRStatement, IRStatementTag, IRPrefixNotOpExpression, IRPrefixPlusOpExpression, IRPrefixNegateOpExpression, IRBinAddExpression, IRBinSubExpression, IRBinMultExpression, IRBinDivExpression, IRNumericEqExpression, IRNumericNeqExpression, IRNumericLessExpression, IRNumericLessEqExpression, IRNumericGreaterExpression, IRNumericGreaterEqExpression, IRLogicAndExpression, IRLogicOrExpression, IRReturnValueSimpleStatement, IRErrorAdditionBoundsCheckStatement, IRErrorSubtractionBoundsCheckStatement, IRErrorMultiplicationBoundsCheckStatement, IRErrorDivisionByZeroCheckStatement, IRTypeDeclSizeRangeCheckCStringStatement, IRTypeDeclSizeRangeCheckUnicodeStringStatement, IRAbortStatement, IRVariableDeclarationStatement, IRVariableInitializationStatement, IRTempAssignExpressionStatement, IRTypeDeclInvariantCheckStatement, IRAccessTypeDeclValueExpression, IRConstructSafeTypeDeclExpression, IRChkLogicImpliesShortCircuitStatement, IRPreconditionCheckStatement, IRPostconditionCheckStatement, IRVariableInitializationDirectInvokeStatement, IRLogicSimpleConditionalExpression, IRLogicConditionalStatement, IRAssertStatement, IRBuiltinBody, IRStandardBody, IRHoleBody, IRIsNoneOptionExpression, IRBinKeyEqDirectExpression, IRIsOptionEqValueExpression, IRIsSomeNeqValueExpression, IRIsOptionNeqValueExpression, IRIsSomeEqValueExpression, IRConstructorSomeTypeExpression, IRLiteralOptionOfNoneExpression, IRConstructOptionFromSomeExpression, IRExtractSomeFromOptionExpression, IRExtractSomeValueFromOptionExpression, IRBinKeyNeqDirectExpression, IRBinKeyLessDirectExpression, IRSimpleIfStatement, IRSimpleIfElseStatement, IRConstructorStandardEntityExpression, IRReturnDirectConstructStatement, IRReturnDirectInvokeStatement, IRReturnDirectInvokeImplicitsStatement, IRVariableInitializationDirectConstructorStatement, IREntityInvariantCheckStatement, IRBoxEntityToConceptRepresentationExpression, IRVariableAssignmentStatement, IRVariableAssignmentDirectInvokeStatement, IRVariableAssignmentDirectConstructorStatement, IRConstructorListEmptyExpression, IRConstructorListSingletonsExpression, IRInvokeSimpleExpression, IRVariableInitializationDirectInvokeWithImplicitStatement, IRVariableAssignmentDirectInvokeWithImplicitStatement, IRReturnDirectConstructWithBoxStatement, IRInvokeSimpleWithImplicitsExpression, IRTempAssignRefInvokeStatement, IRTempAssignStdInvokeStatement, IRVoidInvokeStatement, IRVariableInitializationDirectConstructorWithBoxStatement, IRVariableAssignmentDirectConstructorWithBoxStatement, IRLiteralFormatCStringExpression, IRLiteralFormatStringExpression, IRInterpolateFormatCStringExpression, IRFormatStringTextComponent, IRFormatStringArgComponent, IRTypeDeclFormatCheckCStringStatement, IRLiteralTypedStringExpression, IRAccessFieldSpecialExpression, IRAccessFieldVirtualExpression, IRIsConceptRepresentationOfTypeExpression, IRIsConceptRepresentationSubtypeOfTypeExpression, IRIsNotConceptRepresentationSubtypeOfTypeExpression, IRStaticIsTypeSubtypeOfExpression, IRErrorTypeAssertionCheckStatement, IRUnboxEntityFromConceptRepresentationExpression, IRConvertConceptRepresentationExpression, IRConstructorLambdaExpression, IRMatchExactStatement, IRMatchGeneralStatement, IRBlockStatement, IRErrorExhaustiveStatement, IRTypeDeclNumericRangeCheckStatement, IRTempAssignDirectConstructorStatement, IRConstructorEListExpression, IRAccessEListIndexExpression, IRConstructorMapEntryTypeExpression, IRConstructorMapEmptyExpression, IRConstructorMapSingletonsExpression, IRUpdateLocalDirectStatement, IRUpdateParamDirectStatement, IRConstructorAPISuccessTypeExpression, IRInvokeCallAgentOrAPIExpression, IRConstructorListPassthroughExpression, IRConstructorListMixedExpression, IRLiteralByteBufferExpression, IRInterpolateFormatStringExpression, IRTypeDeclFormatCheckUnicodeStringStatement, IRDebugStatement, IRInvokeTaskActionExpression, IRAbstractBody, IRConstructorGenerateDefaultFieldStatement, IRConstructorSetEmptyExpression, IRConstructorSetSingletonsExpression, IRTempAssignMultiStepStatement } from "../irdefs/irbody.js";
import { IRAbstractCollectionTypeDecl, IRAbstractConceptTypeDecl, IRAbstractEntityTypeDecl, IRAbstractNominalTypeDecl, IRAPIDeniedTypeDecl, IRAPIDroppedTypeDecl, IRAPIErrorTypeDecl, IRAPIRejectedTypeDecl, IRAPIResultEntityTypeDecl, IRAPIResultTypeDecl, IRAPISuccessTypeDecl, IRAssembly, IRConceptTypeDecl, IRConstantDecl, IRConstructableTypeDecl, IRDatatypeMemberEntityTypeDecl, IRDatatypeTypeDecl, IREntityTypeDecl, IREnumTypeDecl, IRFailTypeDecl, IRInternalConceptTypeDecl, IRInvariantDecl, IRInvokeDecl, IRInvokeParameterDecl, IRLambdaParameterPackDecl, IRListTypeDecl, IRMapEntryTypeDecl, IRMapTypeDecl, IRMemberFieldDecl, IROkTypeDecl, IROptionTypeDecl, IRPostConditionDecl, IRPreConditionDecl, IRPrimitiveEntityTypeDecl, IRResultTypeDecl, IRSomeTypeDecl, IRTaskActionDecl, IRTaskDecl, IRTypedeclSimpleTypeDecl, IRTypedeclBoundedTypeDecl, IRTypedeclCStringTypeDecl, IRTypedeclStringTypeDecl, IRValidateDecl, IRTypedeclAbstractTypeDecl, IRVInvokeInfo, IRInvokeMetaDecl, IRSetTypeDecl } from "../irdefs/irassembly.js";
import { IRDashResultTypeSignature, IREListTypeSignature, IRFormatCStringTypeSignature, IRFormatStringTypeSignature, IRFormatTypeSignature, IRLambdaParameterPackTypeSignature, IRNominalTypeSignature, IRTypeSignature, IRVoidTypeSignature } from "../irdefs/irtype.js";
import { IRCodeFileInfo, IRCRegex, IRURegex } from "../irdefs/irsupport.js";

import assert from "node:assert";

const RUNTIME_NAMESPACE = "ᐸRuntimeᐳ";
const CLOSURE_CAPTURE_NAME = "ᐸclosureᐳ";

//Make sure to keep these in sync with runtime limits
const SMALL_CSTRING_MAX_SIZE = 15;
const SMALL_STRING_MAX_SIZE = 3;

class CPPEmitter {
    readonly irasm: IRAssembly;
    readonly typeInfoManager: TypeInfoManager;

    holeidctr: number = 0;

    constructor(irasm: IRAssembly, typeInfoManager: TypeInfoManager) {
        this.irasm = irasm;
        this.typeInfoManager = typeInfoManager;
    }

    private escapeLiteralCChar(b: number): string {
        let escstr = "'";
        
        if(b === 0x5C) {
            escstr += "\\\\";
        }
        else if(b === 0x27) {
            escstr += "\\'";
        }
        else if(b === 0x0A) {
            escstr += "\\n";
        }
        else if(b === 0x09) {
            escstr += "\\t";
        }
        else {
            escstr += String.fromCodePoint(b);
        }
        escstr += "'";

        return escstr;
    }

    private escapeLiteralCString(cstrbytes: number[]): [string, number] {
        let escstr = '"';
        
        for(let i = 0; i < cstrbytes.length; i++) {
            const b = cstrbytes[i];
            
            if(b === 0x5C) {
                escstr += '\\\\';
            }
            else if(b === 0x22) {
                escstr += '\\"';
            }
            else if(b === 0x0A) {
                escstr += '\\n';
            }
            else if(b === 0x09) {
                escstr += '\\t';
            }
            else {
                escstr += String.fromCodePoint(b);
            }
        }
        escstr += '"';

        return [escstr, cstrbytes.length];
    }

    private escapeLiteralUnicodeChar(b: number): string {
        let escstr = "U'";
        
        if(b === 0x5C) {
            escstr += "\\\\";
        }
        else if(b === 0x27) {
            escstr += "\\'";
        }
        else if(b === 0x0A) {
            escstr += "\\n";
        }
        else if(b === 0x09) {
            escstr += "\\t";
        }
        else {
            escstr += (b < 0x20 || b === 0x7F) ? `\\${b.toString(8).padStart(3, "0")}` : String.fromCodePoint(b);
        }
        escstr += "'";

        return escstr;
    }

    private escapeLiteralString(cstrbytes: number[]): [string, number] {
        let escstr = 'U"';
        let lcount = 0;

        for(let i = 0; i < cstrbytes.length; i++) {
            const b = cstrbytes[i];

            if(b === 0x5C) {
                escstr += "\\\\";
                lcount++;
            }
            else if(b === 0x22) {
                escstr += '\\"';
                lcount++;
            }
            else if(b === 0x0A) {
                escstr += "\\n";
                lcount++;
            }
            else if(b === 0x09) {
                escstr += "\\t";
                lcount++;
            }
            else {
                escstr += (b < 0x20 || b === 0x7F) ? `\\${b.toString(8).padStart(3, "0")}` : String.fromCodePoint(b);
                lcount++;
            }
        }
        escstr += '"';

        return [escstr, lcount];
    }

    private isNominalTypeUniqueEntity(t: IRTypeSignature): boolean {
        if(!(t instanceof IRNominalTypeSignature)) {
            return false;
        }

        const decl = this.irasm.alltypes.get(t.tkeystr) as IRAbstractNominalTypeDecl;
        return decl instanceof IRAbstractEntityTypeDecl;
    }

    private isNominalTypeTask(t: IRTypeSignature): boolean {
        if(!(t instanceof IRNominalTypeSignature)) {
            return false;
        }

        return this.irasm.tasks.some((td) => td.tkey === t.tkeystr);
    }

    private getAllConcreteSubtypeOptionsForNominalType(t: IRNominalTypeSignature): IRAbstractEntityTypeDecl[] {
        return (this.irasm.concretesubtypes.get(t.tkeystr) as IRTypeSignature[])
            .map((st) => this.irasm.alltypes.get(st.tkeystr) as IRAbstractEntityTypeDecl);
    }

    private emitIRLiteral(exp: IRLiteralExpression): string {
        const ttag = exp.tag;

        if(ttag === IRExpressionTag.IRLiteralNoneExpression) {
            return "none";
        }
        else if(ttag === IRExpressionTag.IRLiteralOptionOfNoneExpression) {
            const cexp = exp as IRLiteralOptionOfNoneExpression;
            return `${TransformCPPNameManager.convertTypeKey(cexp.opttype.tkeystr)}::none`
        }
        else if(ttag === IRExpressionTag.IRLiteralBoolExpression) {
            return (exp as IRLiteralBoolExpression).value ? "TRUE" : "FALSE";
        }
        else if(ttag === IRExpressionTag.IRLiteralNatExpression) {
            const ll = (exp as IRLiteralNatExpression).value;
            return `${ll.startsWith("+") ? ll.slice(1) : ll}_n`;
        }
        else if(ttag === IRExpressionTag.IRLiteralIntExpression) {
            const ll = (exp as IRLiteralIntExpression).value;
            return `${ll.startsWith("+") ? ll.slice(1) : ll}_i`;
        }
        else if(ttag === IRExpressionTag.IRLiteralChkNatExpression) {
            const ll = (exp as IRLiteralChkNatExpression).value;
            if(ll === "ChkNat::npos") {
                return "ᐸRuntimeᐳ::XChkNat::bliteral()";
            }
            else {
                const nval = BigInt(ll.startsWith("+") ? ll.slice(1) : ll);
                if(nval <= MAX_SAFE_NAT) {
                    return `${ll.startsWith("+") ? ll.slice(1) : ll}_N`;
                }
                else {
                    assert(false, `CPPEmitter: need to do bit shift construction for (really big) safe nat -- ${(exp as IRLiteralChkNatExpression).value}`);
                }
            }
        }
        else if(ttag === IRExpressionTag.IRLiteralChkIntExpression) {
            const ll = (exp as IRLiteralChkIntExpression).value;
            if(ll === "ChkInt::npos") {
                return "ᐸRuntimeᐳ::XChkInt::bliteral()";
            }
            else {
                const ival = BigInt(ll.startsWith("+") ? ll.slice(1) : ll);
                if(MIN_SAFE_INT <= ival && ival <= MAX_SAFE_INT) {
                    return `${ll.startsWith("+") ? ll.slice(1) : ll}_I`;
                }
                else {
                    assert(false, `CPPEmitter: need to do bit shift construction for (really big) safe int -- ${(exp as IRLiteralChkIntExpression).value}`);
                }
            }
        }
        else if(ttag === IRExpressionTag.IRLiteralRationalExpression) {
            assert(false, "Rationals are currently unsupported in CPPEmitter");
        }
        else if(ttag === IRExpressionTag.IRLiteralFloatExpression) {
            return `${(exp as IRLiteralFloatExpression).value}_f`;
        }
        else if(ttag === IRExpressionTag.IRLiteralDecimalExpression) {
            assert(false, "Decimals are currently unsupported in CPPEmitter");
        }
        else if(ttag === IRExpressionTag.IRLiteralDecimalDegreeExpression) {
            assert(false, "Decimal degrees are currently unsupported in CPPEmitter");
        }
        else if(ttag === IRExpressionTag.IRLiteralLatLongCoordinateExpression) {
            assert(false, "Lat/Long coordinates are currently unsupported in CPPEmitter");
        }
        else if(ttag === IRExpressionTag.IRLiteralComplexExpression) {
            return `${RUNTIME_NAMESPACE}::XComplex(${(exp as IRLiteralComplexExpression).real}, ${(exp as IRLiteralComplexExpression).imaginary})`;
        }
        else if(ttag === IRExpressionTag.IRLiteralByteBufferExpression) {
            const bbexp = (exp as IRLiteralByteBufferExpression);
            if(bbexp.bytes.length === 0) {
                return `${RUNTIME_NAMESPACE}::XByteBuffer{}`;
            }
            else {
                const bytes = bbexp.bytes.map((b) => `0x${b.toString(16).padStart(2, '0')}`).join(", ");
                return `${RUNTIME_NAMESPACE}::XByteBuffer::mk({${bytes}})`;
            }
        }
        else if(ttag === IRExpressionTag.IRLiteralUUIDv4Expression) {
            const bytes = (exp as IRLiteralUUIDv4Expression).bytes.map((b) => `0x${b.toString(16).padStart(2, '0')}`).join(", ");
            return `${RUNTIME_NAMESPACE}::XUUIDv4{${bytes}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralUUIDv7Expression) {
            const bytes = (exp as IRLiteralUUIDv7Expression).bytes.map((b) => `0x${b.toString(16).padStart(2, '0')}`).join(", ");
            return `${RUNTIME_NAMESPACE}::XUUIDv7{${bytes}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralSHAContentHashExpression) {
            const bytes = (exp as IRLiteralSHAContentHashExpression).bytes.map((b) => `0x${b.toString(16).padStart(2, '0')}`).join(", ");
            return `${RUNTIME_NAMESPACE}::XSHAContentHash{${bytes}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralTZDateTimeExpression) {
            const dtinfo = (exp as IRLiteralTZDateTimeExpression);
            return `${RUNTIME_NAMESPACE}::XTZDateTime{{${dtinfo.date.year}, ${dtinfo.date.month}, ${dtinfo.date.day}}, {${dtinfo.time.hour}, ${dtinfo.time.minute}, ${dtinfo.time.second}}, "${dtinfo.timezone}"};`;
        }
        else if(ttag === IRExpressionTag.IRLiteralTAITimeExpression) {
            const taiinfo = (exp as IRLiteralTAITimeExpression);
            return `${RUNTIME_NAMESPACE}::XTAITime{{${taiinfo.date.year}, ${taiinfo.date.month}, ${taiinfo.date.day}}, {${taiinfo.time.hour}, ${taiinfo.time.minute}, ${taiinfo.time.second}}};`;
        }
        else if(ttag === IRExpressionTag.IRLiteralPlainDateExpression) {
            const pdate = (exp as IRLiteralPlainDateExpression);
            return `${RUNTIME_NAMESPACE}::XPlainDate{{${pdate.date.year}, ${pdate.date.month}, ${pdate.date.day}}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralPlainTimeExpression) {
            const ptime = (exp as IRLiteralPlainTimeExpression);
            return `${RUNTIME_NAMESPACE}::XPlainTime{{${ptime.time.hour}, ${ptime.time.minute}, ${ptime.time.second}}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralLogicalTimeExpression) {
            const ltime = (exp as IRLiteralLogicalTimeExpression);
            return `${RUNTIME_NAMESPACE}::XLogicalTime{${ltime.ticks}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralISOTimeStampExpression) {
            const isotimestamp = (exp as IRLiteralISOTimeStampExpression);
            return `${RUNTIME_NAMESPACE}::XISOTimeStamp{{${isotimestamp.date.year}, ${isotimestamp.date.month}, ${isotimestamp.date.day}}, {${isotimestamp.time.hour}, ${isotimestamp.time.minute}, ${isotimestamp.time.second}}, ${isotimestamp.milliseconds}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralDeltaDateTimeExpression) {
            const ddtexp = (exp as IRLiteralDeltaDateTimeExpression);
            return `${RUNTIME_NAMESPACE}::XDeltaDateTime{'${ddtexp.sign}', {${ddtexp.deltadate.years}, ${ddtexp.deltadate.months}, ${ddtexp.deltadate.days}}, {${ddtexp.deltatime.hours}, ${ddtexp.deltatime.minutes}, ${ddtexp.deltatime.seconds}}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralDeltaISOTimeStampExpression) {
            const itsexp = (exp as IRLiteralDeltaISOTimeStampExpression);
            return `${RUNTIME_NAMESPACE}::XDeltaISOTimeStamp{'${itsexp.sign}', {${itsexp.deltadate.years}, ${itsexp.deltadate.months}, ${itsexp.deltadate.days}}, {${itsexp.deltatime.hours}, ${itsexp.deltatime.minutes}, ${itsexp.deltatime.seconds}}, ${itsexp.deltamilliseconds}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralDeltaSecondsExpression) {
            const dsexp = (exp as IRLiteralDeltaSecondsExpression);
            return `${RUNTIME_NAMESPACE}::XDeltaSeconds{'${dsexp.sign}', ${dsexp.seconds}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralDeltaLogicalTimeExpression) {
            const dltexp = (exp as IRLiteralDeltaLogicalTimeExpression);
            return `${RUNTIME_NAMESPACE}::XDeltaLogicalTime{'${dltexp.sign}', ${dltexp.ticks}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralUnicodeRegexExpression) {
            return `Regex{${(exp as IRLiteralUnicodeRegexExpression).regexID}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralCRegexExpression) {
            return `CRegex{${(exp as IRLiteralCRegexExpression).regexID}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralByteExpression) {
            const b = (exp as IRLiteralByteExpression).value;
            return `${RUNTIME_NAMESPACE}::XByte{0x${b.toString(16).padStart(2, '0')}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralCCharExpression) {
            const escstr = this.escapeLiteralCChar((exp as IRLiteralCCharExpression).value);
            return `${RUNTIME_NAMESPACE}::XCChar{${escstr}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralUnicodeCharExpression) {
            const escstr = this.escapeLiteralUnicodeChar((exp as IRLiteralUnicodeCharExpression).value);
            return `${RUNTIME_NAMESPACE}::XUnicodeChar{${escstr}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralCStringExpression) {
            const [escstr, lcount] = this.escapeLiteralCString((exp as IRLiteralStringExpression).bytes);

            if(lcount <= SMALL_CSTRING_MAX_SIZE) {
                return `${escstr}_cs`;
            }
            else {
                return `${RUNTIME_NAMESPACE}::XCString::mk(${escstr}, ${lcount})`;
            }
        }
        else if(ttag === IRExpressionTag.IRLiteralStringExpression) {
            const [ustr, lcount] = this.escapeLiteralString((exp as IRLiteralStringExpression).bytes);
        
            if(lcount <= SMALL_STRING_MAX_SIZE) {
                return `${ustr}_us`;
            }
            else {
                return `${RUNTIME_NAMESPACE}::XString::mk(${ustr}, ${lcount})`;
            }
        }
        else if(ttag === IRExpressionTag.IRLiteralFormatStringExpression) {
            const ilfsexp = exp as IRLiteralFormatStringExpression;
            return `${RUNTIME_NAMESPACE}::XFString{${ilfsexp.fmtid}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralFormatCStringExpression) {
            const ilfcsexp = exp as IRLiteralFormatCStringExpression;
            return `${RUNTIME_NAMESPACE}::XFCString{${ilfcsexp.fmtid}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralTypedExpression) {
            const ilte = exp as IRLiteralTypedExpression
            const cce = TransformCPPNameManager.generateNameForConstructor(ilte.constype.tkeystr);

            return `${cce}{${this.emitIRLiteral(ilte.value as IRLiteralExpression)}}`;
        }
        else if(ttag === IRExpressionTag.IRLiteralTypedCStringExpression) {
            const ilte = exp as IRLiteralTypedCStringExpression
            const cce = TransformCPPNameManager.convertTypeKey(ilte.constype.tkeystr);
            const [escstr, lcount] = this.escapeLiteralCString(ilte.bytes);

            if(lcount <= SMALL_CSTRING_MAX_SIZE) {
                return `${cce}(${escstr}_cs)`;
            }
            else {
                return `${cce}(${RUNTIME_NAMESPACE}::XCString::mk(${escstr}, ${lcount}))`;
            }
        }
        else if(ttag === IRExpressionTag.IRLiteralTypedStringExpression) {
            const ilte = exp as IRLiteralTypedStringExpression
            const cce = TransformCPPNameManager.convertTypeKey(ilte.constype.tkeystr);
            const [escstr, lcount] = this.escapeLiteralString(ilte.bytes);

            if(lcount <= SMALL_STRING_MAX_SIZE) {
                return `${cce}(${escstr}_us)`;
            }
            else {
                return `${cce}(${RUNTIME_NAMESPACE}::XString::mk(${escstr}, ${lcount}))`;
            }
        }
        else {
            assert(false, `CPPEmitter: Unsupported IR literal type -- ${exp.constructor.name}`);
        }
    }

    private emitIRImmediateExpression(exp: IRImmediateExpression): string {
        if(exp instanceof IRLiteralExpression) {
            return this.emitIRLiteral(exp);
        }
        else {
            const ttag = exp.tag;
            
            if(ttag === IRExpressionTag.IRAccessConstantExpression) {
                return TransformCPPNameManager.generateNameForConstantKey((exp as IRAccessConstantExpression).constkey) + "()";
            }
            else if(ttag === IRExpressionTag.IRAccessEnumExpression) {
                return TransformCPPNameManager.generateNameForEnumKey((exp as IRAccessEnumExpression).tkey, (exp as IRAccessEnumExpression).membername);
            }
            else if (ttag === IRExpressionTag.IRAccessParameterVariableExpression) {
                return TransformCPPNameManager.convertIdentifier((exp as IRAccessParameterVariableExpression).pname);
            }
            else if(ttag === IRExpressionTag.IRAccessLocalVariableExpression) {
                return TransformCPPNameManager.convertIdentifier((exp as IRAccessLocalVariableExpression).vname);
            }
            else if(ttag === IRExpressionTag.IRAccessCapturedVariableExpression) {
                const cve = exp as IRAccessCapturedVariableExpression;
                return `${CLOSURE_CAPTURE_NAME}.${TransformCPPNameManager.convertIdentifier(cve.vname)}`;
            }
            else if(ttag === IRExpressionTag.IRAccessTempVariableExpression) {
                return TransformCPPNameManager.convertTempVariable((exp as IRAccessTempVariableExpression).tvid);
            }
            else if(ttag === IRExpressionTag.IRConstructorLambdaExpression) {
                const clexp = exp as IRConstructorLambdaExpression;
                const ctype = TransformCPPNameManager.convertTypeKey(clexp.ltype.tkeystr);
                return `${ctype}_ldata_{${clexp.values.map((v) => this.emitIRSimpleExpression(v, false)).join(", ")}}`;
            }
            else {
                assert(false, `CPPEmitter: Unsupported IR immediate expression type -- ${exp.constructor.name}`);
            }
        }
    }

    private emitIRSimpleExpression(exps: IRSimpleExpression, toplevel: boolean): string {
        if(exps instanceof IRImmediateExpression) {
            return this.emitIRImmediateExpression(exps);
        }
        else {
            const ttag = exps.tag;

            let bstr = "";
            if(ttag === IRExpressionTag.IRAccessTypeDeclValueExpression) {
                const cexp = exps as IRAccessTypeDeclValueExpression;
                bstr = `${this.emitIRSimpleExpression(cexp.exp, false)}.value`;
            }
            else if(ttag === IRExpressionTag.IRConstructSafeTypeDeclExpression) {
                const cexp = exps as IRConstructSafeTypeDeclExpression;
                bstr = `${TransformCPPNameManager.generateNameForConstructor(cexp.constype.tkeystr)}{${this.emitIRSimpleExpression(cexp.value, toplevel)}}`;
            }
            else if(ttag === IRExpressionTag.IRConstructorSomeTypeExpression) {
                const cexp = exps as IRConstructorSomeTypeExpression;
                bstr = `${TransformCPPNameManager.generateNameForConstructor(cexp.oftype.tkeystr)}{${this.emitIRSimpleExpression(cexp.value, true)}}`;
            }
            else if(ttag === IRExpressionTag.IRConstructorOkTypeExpression) {
                assert(false, "CPPEmitter: need to implement ok type expression emission");
            }
            else if(ttag === IRExpressionTag.IRConstructorFailTypeExpression) {
                assert(false, "CPPEmitter: need to implement fail type expression emission");
            }
            else if(ttag === IRExpressionTag.IRConstructorAPISuccessTypeExpression) {
                const cexp = exps as IRConstructorAPISuccessTypeExpression;
                bstr = `${TransformCPPNameManager.generateNameForConstructor(cexp.oftype.tkeystr)}{{}, ${this.emitIRSimpleExpression(cexp.value, true)}}`;
            }
            else if(ttag === IRExpressionTag.IRConstructorMapEntryTypeExpression) {
                const cexp = exps as IRConstructorMapEntryTypeExpression;
                bstr = `${TransformCPPNameManager.generateNameForConstructor(cexp.oftype.tkeystr)}{${this.emitIRSimpleExpression(cexp.key, false)}, ${this.emitIRSimpleExpression(cexp.value, false)}}`;
            }
            else if(ttag === IRExpressionTag.IRConstructorEListExpression) {
                const cexp = exps as IRConstructorEListExpression;
                bstr = `${this.typeInfoManager.emitTypeAsStd(cexp.eltype.tkeystr)}{${cexp.values.map((v) => this.emitIRSimpleExpression(v, true)).join(", ")}}`;
            }
            else if(ttag === IRExpressionTag.IRPrefixNotOpExpression) {
                bstr = `!${this.emitIRSimpleExpression((exps as IRPrefixNotOpExpression).exp, false)}`;
            }
            else if(ttag === IRExpressionTag.IRPrefixPlusOpExpression) {
                bstr = `${this.emitIRSimpleExpression((exps as IRPrefixPlusOpExpression).exp, toplevel)}`;
            }
            else if(ttag === IRExpressionTag.IRPrefixNegateOpExpression) {
                bstr = `-${this.emitIRSimpleExpression((exps as IRPrefixNegateOpExpression).exp, false)}`;
            }
            else if(ttag === IRExpressionTag.IRBinAddExpression) {
                const bexp = exps as IRBinAddExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} + ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRBinSubExpression) {
                const bexp = exps as IRBinSubExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} - ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRBinMultExpression) {
                const bexp = exps as IRBinMultExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} * ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRBinDivExpression) {
                const bexp = exps as IRBinDivExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} / ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRNumericEqExpression) {
                const bexp = exps as IRNumericEqExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} == ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRNumericNeqExpression) {
                const bexp = exps as IRNumericNeqExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} != ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRNumericLessExpression) {
                const bexp = exps as IRNumericLessExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} < ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRNumericLessEqExpression) {
                const bexp = exps as IRNumericLessEqExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} <= ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRNumericGreaterExpression) {
                const bexp = exps as IRNumericGreaterExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} > ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRNumericGreaterEqExpression) {
                const bexp = exps as IRNumericGreaterEqExpression;
                bstr = `${this.emitIRSimpleExpression(bexp.left, false)} >= ${this.emitIRSimpleExpression(bexp.right, false)}`;
            }
            else if(ttag === IRExpressionTag.IRIsNoneOptionExpression) {
                const nexp = exps as IRIsNoneOptionExpression;
                bstr = `${this.emitIRSimpleExpression(nexp.exp, false)}.isNone()`;
            }
            else if(ttag === IRExpressionTag.IRIsNotNoneOptionExpression) {
                const nexp = exps as IRIsNoneOptionExpression;
                bstr = `!${this.emitIRSimpleExpression(nexp.exp, false)}.isNone()`;
            }
            else if(ttag === IRExpressionTag.IRIsOptionEqValueExpression) {
                const eqvop = exps as IRIsOptionEqValueExpression;
                const optexp = this.emitIRSimpleExpression(eqvop.optexp, false);
                const valexp = this.emitIRSimpleExpression(eqvop.valexp, false);
                bstr = `${optexp} == ${valexp}`;
            }
            else if(ttag === IRExpressionTag.IRIsOptionNeqValueExpression) {
                const eqvop = exps as IRIsOptionNeqValueExpression
                const optexp = this.emitIRSimpleExpression(eqvop.optexp, false);
                const valexp = this.emitIRSimpleExpression(eqvop.valexp, false);
                bstr = `${optexp} != ${valexp}`;
            }
            else if(ttag === IRExpressionTag.IRIsSomeEqValueExpression) {
                const eqvop = exps as IRIsSomeEqValueExpression;
                const optexp = this.emitIRSimpleExpression(eqvop.someexp, false);
                const valexp = this.emitIRSimpleExpression(eqvop.valexp, false);
                bstr = `${optexp} == ${valexp}`;
            }
            else if(ttag === IRExpressionTag.IRIsSomeNeqValueExpression) {
                const eqvop = exps as IRIsSomeNeqValueExpression;
                const optexp = this.emitIRSimpleExpression(eqvop.someexp, false);
                const valexp = this.emitIRSimpleExpression(eqvop.valexp, false);
                bstr = `${optexp} != ${valexp}`;
            }
            else if(ttag === IRExpressionTag.IRBinKeyEqDirectExpression) {
                const bexp = exps as IRBinKeyEqDirectExpression;
                const leftexp = this.emitIRSimpleExpression(bexp.left, false);
                const rightexp = this.emitIRSimpleExpression(bexp.right, false);
                bstr = `${leftexp} == ${rightexp}`;
            }
            else if(ttag === IRExpressionTag.IRBinKeyNeqDirectExpression) {
                const bexp = exps as IRBinKeyNeqDirectExpression;
                const leftexp = this.emitIRSimpleExpression(bexp.left, false);
                const rightexp = this.emitIRSimpleExpression(bexp.right, false);
                bstr = `${leftexp} != ${rightexp}`;
            }
            else if(ttag === IRExpressionTag.IRBinKeyLessDirectExpression) {
                const bexp = exps as IRBinKeyLessDirectExpression;
                const leftexp = this.emitIRSimpleExpression(bexp.left, false);
                const rightexp = this.emitIRSimpleExpression(bexp.right, false);
                bstr = `${leftexp} < ${rightexp}`;
            }
            else if(ttag === IRExpressionTag.IRLogicAndExpression) {
                const bexp = exps as IRLogicAndExpression;
                const args = bexp.args.map((arg) => this.emitIRSimpleExpression(arg, false));
                bstr = args.join(" & ");
            }
            else if(ttag === IRExpressionTag.IRLogicOrExpression) {
                const bexp = exps as IRLogicOrExpression;
                const args = bexp.args.map((arg) => this.emitIRSimpleExpression(arg, false));
                bstr = args.join(" | ");
            }
            else if(ttag === IRExpressionTag.IRLogicSimpleConditionalExpression) {
                const cexp = exps as IRLogicSimpleConditionalExpression;
                bstr = `(${this.emitIRSimpleExpression(cexp.condition, false)} ? ${this.emitIRSimpleExpression(cexp.trueexp, false)} : ${this.emitIRSimpleExpression(cexp.falseexp, false)})`;
            }
            else if(ttag === IRExpressionTag.IRConstructOptionFromSomeExpression) {
                const cexp = exps as IRConstructOptionFromSomeExpression;
                const octype = TransformCPPNameManager.convertTypeKey(cexp.opttype.tkeystr);
                bstr = `${octype}{${this.emitIRSimpleExpression(cexp.value, true)}}`;
            }
            else if(ttag === IRExpressionTag.IRExtractSomeFromOptionExpression) {
                const eexp = exps as IRExtractSomeFromOptionExpression;
                bstr = `${this.emitIRSimpleExpression(eexp.value, false)}.asSome()`;
            }
            else if(ttag === IRExpressionTag.IRExtractSomeValueFromOptionExpression) {
                const eexp = exps as IRExtractSomeValueFromOptionExpression;
                bstr = `${this.emitIRSimpleExpression(eexp.value, false)}.unwrap()`;
            }
            else if(ttag === IRExpressionTag.IRConstructResultFromOkExpression) {
                assert(false, "CPPEmitter: need to implement construct ok from result expression");
            }
            else if(ttag === IRExpressionTag.IRConstructResultFromFailExpression) {
                assert(false, "CPPEmitter: need to implement construct fail from result expression");
            }
            else if(ttag === IRExpressionTag.IRExtractOkFromResultExpression) {
                assert(false, "CPPEmitter: need to implement extract ok from result expression");
            }
            else if(ttag === IRExpressionTag.IRExtractOkValueFromResultExpression) {
                assert(false, "CPPEmitter: need to implement extract ok value from result expression");
            }
            else if(ttag === IRExpressionTag.IRExtractFailFromResultExpression) {
                assert(false, "CPPEmitter: need to implement extract fail from result expression");
            }
            else if(ttag === IRExpressionTag.IRExtractFailValueFromResultExpression) {
                assert(false, "CPPEmitter: need to implement extract fail value from result expression");
            }
            else if(ttag === IRExpressionTag.IRIsConceptRepresentationOfTypeExpression) {
                const crep = exps as IRIsConceptRepresentationOfTypeExpression;
                const gmgr = TransformCPPNameManager.generateTypeInfoNameForTypeKey(crep.targettype.tkeystr);
                bstr = `${this.emitIRSimpleExpression(crep.exp, false)}.uval.isTypeOf(&${gmgr})`;
            }
            else if(ttag === IRExpressionTag.IRIsNotConceptRepresentationOfTypeExpression) {
                const crep = exps as IRIsConceptRepresentationOfTypeExpression;
                const gmgr = TransformCPPNameManager.generateTypeInfoNameForTypeKey(crep.targettype.tkeystr);
                bstr = `${this.emitIRSimpleExpression(crep.exp, false)}.uval.isNotTypeOf(&${gmgr})`;
            }
            else if(ttag === IRExpressionTag.IRIsConceptRepresentationSubtypeOfTypeExpression) {
                const crep = exps as IRIsConceptRepresentationSubtypeOfTypeExpression;
                const gmgr = TransformCPPNameManager.generateTypeInfoNameForTypeKey(crep.targettype.tkeystr);
                bstr = `${this.emitIRSimpleExpression(crep.exp, false)}.uval.isSubtypeOf(&${gmgr})`;
            }
            else if(ttag === IRExpressionTag.IRIsNotConceptRepresentationSubtypeOfTypeExpression) {
                const crep = exps as IRIsNotConceptRepresentationSubtypeOfTypeExpression;
                const gmgr = TransformCPPNameManager.generateTypeInfoNameForTypeKey(crep.targettype.tkeystr);
                bstr = `${this.emitIRSimpleExpression(crep.exp, false)}.uval.isNotSubtypeOf(&${gmgr})`;
            }
            else if(ttag === IRExpressionTag.IRStaticIsTypeSubtypeOfExpression) {
                const stso = exps as IRStaticIsTypeSubtypeOfExpression;
                const subgmgr = TransformCPPNameManager.generateTypeInfoNameForTypeKey(stso.exptype.tkeystr);
                const supergmgr = TransformCPPNameManager.generateTypeInfoNameForTypeKey(stso.targettype.tkeystr);
                
                const op = stso.isnot ? "isNotSubtypeOf" : "isSubtypeOf";
                bstr = `${RUNTIME_NAMESPACE}::${op}(&${subgmgr}, &${supergmgr})`;
            }
            else if(ttag === IRExpressionTag.IRBoxEntityToConceptRepresentationExpression) {
                const bexp = exps as IRBoxEntityToConceptRepresentationExpression;
                const ctype = TransformCPPNameManager.convertTypeKey(bexp.totype.tkeystr); 
                bstr = `${ctype}{${this.emitIRSimpleExpression(bexp.value, true)}}`;
            }
            else if(ttag === IRExpressionTag.IRUnboxEntityFromConceptRepresentationExpression) {
                const ubexp = exps as IRUnboxEntityFromConceptRepresentationExpression;
                const member = TransformCPPNameManager.generateNameForUnionMember(ubexp.totype.tkeystr)
                bstr = `${this.emitIRSimpleExpression(ubexp.value, false)}.uval.data.${member}`;
            }
            else if(ttag === IRExpressionTag.IRConvertConceptRepresentationExpression) {
                const cexp = exps as IRConvertConceptRepresentationExpression;
                const totype = TransformCPPNameManager.convertTypeKey(cexp.totype.tkeystr);
                const tounion =TransformCPPNameManager.generateNameForUnionType(cexp.totype.tkeystr);
                bstr = `${this.emitIRSimpleExpression(cexp.value, false)}.convert<${totype}, ${tounion}>()`;
            }
            else if(ttag === IRExpressionTag.IRAccessFieldSpecialExpression) {
                const afse = exps as IRAccessFieldSpecialExpression;
                const mname = TransformCPPNameManager.convertIdentifier(afse.fieldname);
                return `${this.emitIRSimpleExpression(afse.eexp, false)}.${mname}`;
            }
            else if(ttag === IRExpressionTag.IRAccessFieldDirectExpression) {
                const afse = exps as IRAccessFieldSpecialExpression;
                const tinfo = this.typeInfoManager.getTypeInfo(afse.eexptype.tkeystr);

                const mname = TransformCPPNameManager.convertIdentifier(afse.fieldname);
                return `${this.emitIRSimpleExpression(afse.eexp, false)}${tinfo.getAccessor()}${mname}`;
            }
            else if(ttag === IRExpressionTag.IRAccessFieldVirtualExpression) {
                const afse = exps as IRAccessFieldVirtualExpression;
                const tinfo = this.typeInfoManager.getTypeInfo(afse.eexptype.tkeystr);

                const mname = TransformCPPNameManager.convertIdentifier(afse.fieldname);
                if(this.isNominalTypeUniqueEntity(afse.eexptype) || this.isNominalTypeTask(afse.eexptype as IRNominalTypeSignature)) {
                    return `${this.emitIRSimpleExpression(afse.eexp, false)}${tinfo.getAccessor()}${mname}`;
                }
                else {
                    const allsubs = this.getAllConcreteSubtypeOptionsForNominalType(afse.eexptype as IRNominalTypeSignature);
                    const fieldpfxs = allsubs.map((tt) => {
                        const fidx = tt.saturatedBFieldInfo.findIndex((bf) => bf.fname === afse.fieldname);
                        return tt.saturatedBFieldInfo.slice(0, fidx + 1);
                    });

                    const ffp = fieldpfxs[0];
                    const safepfxs = fieldpfxs.every((fp) => {
                        if(fp.length !== ffp.length) {
                            return false;
                        }
                        for(let i = 0; i < fp.length; i++) {
                            if(fp[i].fkey !== ffp[i].fkey) {
                                return false;
                            }
                        }
                        return true;
                    });

                    if(safepfxs) {
                        const rtype = this.typeInfoManager.emitTypeAsStd(afse.fieldtype.tkeystr);
                        const offset = ffp.slice(0, -1).map((bf) => this.typeInfoManager.getTypeInfo(bf.ftype.tkeystr).slotcount).reduce((a, b) => a + b, 0);
                        return `${this.emitIRSimpleExpression(afse.eexp, false)}.accessfield<${rtype}, ${offset}>()`;
                    }
                    else {
                        assert(false, "CPPEmitter: need to implement safe virtual field access for non-unique entity nominal types");
                    }
                }
            }
            else if(ttag === IRExpressionTag.IRAccessEListIndexExpression) {
                const iexp = exps as IRAccessEListIndexExpression;
                return `${this.emitIRSimpleExpression(iexp.eexp, false)}.at<${iexp.idx}, ${this.typeInfoManager.emitTypeAsStd(iexp.eltype.entries[iexp.idx].tkeystr)}>()`;
            }
            else if(ttag === IRExpressionTag.IRConstructorListEmptyExpression) {
                const elcexp = exps as IRConstructorListEmptyExpression;
                return `${TransformCPPNameManager.generateNameForConstructor(elcexp.constype.tkeystr)}{}`;
            }
            else if(ttag === IRExpressionTag.IRConstructorSetEmptyExpression) {
                const elcexp = exps as IRConstructorSetEmptyExpression;
                return `${TransformCPPNameManager.generateNameForConstructor(elcexp.constype.tkeystr)}{}`;
            }
            else if(ttag === IRExpressionTag.IRConstructorMapEmptyExpression) {
                const icmee = exps as IRConstructorMapEmptyExpression;
                return `${TransformCPPNameManager.convertTypeKey(icmee.constype.tkeystr)}{}`;
            }
            else {
                assert(false, `CPPEmitter: Unsupported IR simple expression type -- ${exps.constructor.name}`);
            }

            return toplevel ? bstr : `(${bstr})`;
        }
    }

    private emitExpression(exp: IRExpression, toplevel: boolean): string {
        if(exp instanceof IRSimpleExpression) {
            return this.emitIRSimpleExpression(exp, toplevel);
        }
        else {
            const ttag = exp.tag;
            
            if(ttag === IRExpressionTag.IRAccessEnvHasExpression) {
                const iehe = exp as IRAccessEnvHasExpression;
                return `${RUNTIME_NAMESPACE}::XBool::from(${RUNTIME_NAMESPACE}::tl_bosque_info.current_task->environment.has(${RUNTIME_NAMESPACE}::XCString::mk(${this.escapeLiteralCString(iehe.keybytes)})))`;
            }
            else if(ttag === IRExpressionTag.IRAccessEnvGetExpression) {
                const iege = exp as IRAccessEnvGetExpression;
                return `${RUNTIME_NAMESPACE}::XCString::fromstd(${RUNTIME_NAMESPACE}::tl_bosque_info.current_task->environment.get(${RUNTIME_NAMESPACE}::XCString::mk(${this.escapeLiteralCString(iege.keybytes)}))->value)`;
            }
            else if(ttag === IRExpressionTag.IRAccessEnvTryGetExpression) {
                const iege = exp as IRAccessEnvTryGetExpression;
                
                const chkstr = `${RUNTIME_NAMESPACE}::tl_bosque_info.current_task->environment.has(${RUNTIME_NAMESPACE}::XCString::mk(${this.escapeLiteralCString(iege.keybytes)}))`;
                const gettype = `${RUNTIME_NAMESPACE}::tl_bosque_info.current_task->environment.get(${RUNTIME_NAMESPACE}::XCString::mk(${this.escapeLiteralCString(iege.keybytes)}))->typeinfo`;
                const getstr = `${RUNTIME_NAMESPACE}::XCString::fromstd(${RUNTIME_NAMESPACE}::tl_bosque_info.current_task->environment.get(${RUNTIME_NAMESPACE}::XCString::mk(${this.escapeLiteralCString(iege.keybytes)}))->value)`;

                const makeopt = `${RUNTIME_NAMESPACE}::XOption<${TransformCPPNameManager.convertTypeKey(iege.oftype.tkeystr)}>::makeSome(${gettype}, ${getstr})`;
                const makenone = `${RUNTIME_NAMESPACE}::XOption<${TransformCPPNameManager.convertTypeKey(iege.oftype.tkeystr)}>::none`;
                return `(${chkstr} ? ${makeopt} : ${makenone})`;
            }
            else if(ttag === IRExpressionTag.IRTaskAccessIDExpression) {
                return `${RUNTIME_NAMESPACE}::tl_bosque_info.current_task->taskid`;
            }
            else if(ttag === IRExpressionTag.IRTaskAccessParentIDExpression) {
                return `(${RUNTIME_NAMESPACE}::tl_bosque_info.current_task->parent !== nullptr ? ${RUNTIME_NAMESPACE}::tl_bosque_info.current_task->parent->taskid : ${RUNTIME_NAMESPACE}::XUUIDv4::nil())`;
            }
            else if(ttag === IRExpressionTag.IRConstructorStandardEntityExpression) {
                const iccse = exp as IRConstructorStandardEntityExpression;
                const tlinfo = this.typeInfoManager.getTypeInfo(iccse.constype.tkeystr);
                
                const cce = TransformCPPNameManager.generateNameForConstructor(iccse.constype.tkeystr);
                const args = iccse.values.map((vv) => this.emitIRSimpleExpression(vv, true)).join(", ");

                if(tlinfo.tag === LayoutTag.Value) {    
                    return `${cce}{${args}}`;
                }
                else {
                    return `ᐸRuntimeᐳ::${cce}_allocator.allocate(${args})`;
                }
            }
            else if(ttag === IRExpressionTag.IRConstructorListPassthroughExpression) {
                const ilpse = exp as IRConstructorListPassthroughExpression;
                return `${this.emitIRSimpleExpression(ilpse.ptl, false)}`;
            }
            else if(ttag === IRExpressionTag.IRConstructorListSingletonsExpression) {
                const iclse = exp as IRConstructorListSingletonsExpression;
                const cce = TransformCPPNameManager.convertTypeKey(iclse.constype.tkeystr);
                const args = iclse.elements.map((vv) => this.emitIRSimpleExpression(vv, true)).join(", ");

                const ldecl = this.irasm.alltypes.get(iclse.constype.tkeystr) as IRListTypeDecl;
                const tinfot = this.typeInfoManager.getTypeInfo(ldecl.oftype.tkeystr);
                if(iclse.elements.length <= LIST_T_INLINE_CAPACITY(tinfot.bytesize)) {
                    return `${cce}::mki({${args}})`;
                }
                else {
                    return `${cce}::mk({${args}})`;
                }
            }
            else if(ttag === IRExpressionTag.IRConstructorListMixedExpression) {
                const iclme = exp as IRConstructorListMixedExpression;
                const cce = TransformCPPNameManager.convertTypeKey(iclme.constype.tkeystr);

                let chain = `${cce}{}`;
                for(let i = 0; i < iclme.elements.length; i++) {
                    const el = iclme.elements[i];

                    if(el.kind === "positional") {
                        chain = `${chain}.pushBack(${this.emitIRSimpleExpression(el.value, true)})`;
                    }
                    else if(el.kind === "directappend") {
                        chain = `${chain}.mk_mixed_append(${this.emitIRSimpleExpression(el.value, true)})`;
                    }
                    else {
                        const imexp = this.emitIRImmediateExpression(el.value as IRImmediateExpression);
                        chain = `${chain}.mk_mixed_append(${cce}::mkspread(${imexp}.begin(), ${imexp}.end(), ${imexp}.size()))`;
                    }
                }

                return chain;
            }
            else if(ttag === IRExpressionTag.IRConstructorSetSingletonsExpression) {
                const icmse = exp as IRConstructorSetSingletonsExpression;
                const cce = TransformCPPNameManager.convertTypeKey(icmse.constype.tkeystr);
                const args = icmse.elements.map((vv) => this.emitIRSimpleExpression(vv, true)).join(", ");

                return `${cce}::mk({${args}})`;
            }
            else if(ttag === IRExpressionTag.IRConstructorMapSingletonsExpression) {
                const icmse = exp as IRConstructorMapSingletonsExpression;
                const cce = TransformCPPNameManager.convertTypeKey(icmse.constype.tkeystr);
                const args = icmse.elements.map((vv) => this.emitIRSimpleExpression(vv, true)).join(", ");

                return `${cce}::mk({${args}})`;
            }
            else if(ttag === IRExpressionTag.IRInvokeSimpleExpression) {
                const iise = exp as IRInvokeSimpleExpression;                
                
                const aargs = iise.args.map((arg) => this.emitIRSimpleExpression(arg, true));
                return `${TransformCPPNameManager.convertInvokeKey(iise.ikey)}(${aargs.join(", ")})`;
            }
           else if(ttag === IRExpressionTag.IRInvokeSimpleWithImplicitsExpression) {
                const iise = exp as IRInvokeSimpleWithImplicitsExpression;
                
                const aargs = iise.args.map((arg) => this.emitIRSimpleExpression(arg, true));
                return `${TransformCPPNameManager.convertInvokeKey(iise.ikey)}(${aargs.join(", ")})`;
            }
            else if(ttag === IRExpressionTag.IRInvokeCallAgentOrAPIExpression) {
                const aaexp = exp as IRInvokeCallAgentOrAPIExpression;
                const aargs = aaexp.args.map((arg) => this.emitIRSimpleExpression(arg, true));

                if(aaexp.external) {
                    if(aaexp.bterms.length === 0) {
                        return `${aaexp.bname}(${aargs.join(", ")})`;
                    }
                    else {
                        const tids = aaexp.bterms.map((tt) => this.typeInfoManager.getTypeInfo(tt.tkeystr).bsqtypeid);
                        return `${aaexp.bname}(${tids.join(", ")}${aargs.length > 0 ? ", " : ""}${aargs.join(", ")})`;
                    }
                }
                else {
                    return `${TransformCPPNameManager.convertInvokeKey(aaexp.ikey)}(${aargs.join(", ")})`;
                }
            }
            else if(ttag === IRExpressionTag.IRInvokeTaskActionExpression) {
                const texp = exp as IRInvokeTaskActionExpression;
                const aargs = texp.args.map((arg) => this.emitIRSimpleExpression(arg, true));

                return `${TransformCPPNameManager.convertInvokeKey(texp.ikey)}(${aargs.join(", ")})`;
            }
            else if(ttag === IRExpressionTag.IRInterpolateFormatCStringExpression) {
                const ifcsexp = exp as IRInterpolateFormatCStringExpression;
                const icfs = this.emitIRSimpleExpression(ifcsexp.fmtString, true);
                const argstrs = ifcsexp.args.map((arg) => this.emitIRSimpleExpression(arg, true));
                return `${RUNTIME_NAMESPACE}::XFCString::interpolate<${argstrs.length}>(${icfs}.fcid, { ${argstrs.join(", ")} })`;
            }
            else if(ttag === IRExpressionTag.IRInterpolateFormatStringExpression) {
                const ifcsexp = exp as IRInterpolateFormatStringExpression;
                const icfs = this.emitIRSimpleExpression(ifcsexp.fmtString, true);
                const argstrs = ifcsexp.args.map((arg) => this.emitIRSimpleExpression(arg, true));
                return `${RUNTIME_NAMESPACE}::XFString::interpolate<${argstrs.length}>(${icfs}.fcid, { ${argstrs.join(", ")} })`;
            }
            else {
                assert(false, `CPPEmitter: Unsupported IR expression type -- ${exp.constructor.name}`);
            }
        }
    }

    private emitAtomicStatement(stmt: IRAtomicStatement): string {
        const ttag = stmt.tag;

        if(ttag === IRStatementTag.IRNopStatement) {
            return ";";
        }
        else if(ttag === IRStatementTag.IRTempAssignExpressionStatement) {
            const tase = stmt as IRTempAssignExpressionStatement;
            
            const vdecltype = this.typeInfoManager.emitTypeAsStd(tase.ttype.tkeystr);
            const wval = this.emitExpression(tase.rhs, true);
            return `${vdecltype} ${TransformCPPNameManager.convertTempVariable(tase.tvid)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRTempAssignMultiStepStatement) {
            const tams = stmt as IRTempAssignMultiStepStatement;

            const vdecltype = this.typeInfoManager.emitTypeAsStd(tams.ttype.tkeystr);
            const rhsops = tams.rhsops.map((op) => this.emitAtomicStatement(op)).join(" ");
            const rhsexp = this.emitExpression(tams.rhsexp, true);
            return `${vdecltype} ${TransformCPPNameManager.convertTempVariable(tams.tvid)}; { ${rhsops} ${TransformCPPNameManager.convertTempVariable(tams.tvid)} = ${rhsexp}; }`
        }
        else if(ttag === IRStatementTag.IRTempAssignStdInvokeStatement) {
            const tasi = stmt as IRTempAssignStdInvokeStatement;
            
            const vdecltype = this.typeInfoManager.emitTypeAsStd(tasi.ttype.tkeystr);
            const wval = this.emitExpression(tasi.rhs, true);
            return `${vdecltype} ${TransformCPPNameManager.convertTempVariable(tasi.tvid)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRTempAssignRefInvokeStatement) {
            const tare = stmt as IRTempAssignRefInvokeStatement;
            
            const vdecltype = this.typeInfoManager.emitTypeAsStd(tare.ttype.tkeystr);
            const wval = this.emitExpression(tare.rhs, true);
            return `${vdecltype} ${TransformCPPNameManager.convertTempVariable(tare.tvid)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRTempAssignDirectConstructorStatement) {
            const tadc = stmt as IRTempAssignDirectConstructorStatement;

            const vdecltype = this.typeInfoManager.emitTypeAsStd(tadc.ttype.tkeystr);
            const wval = this.emitExpression(tadc.rhs, true);
            return `${vdecltype} ${TransformCPPNameManager.convertTempVariable(tadc.tvid)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRVariableDeclarationStatement) {
            const vdeclstmt = stmt as IRVariableDeclarationStatement;

            const vdecltype = this.typeInfoManager.emitTypeAsStd(vdeclstmt.vtype.tkeystr);
            return `${vdecltype} ${TransformCPPNameManager.convertIdentifier(vdeclstmt.vname)};`
        }
        else if(ttag === IRStatementTag.IRVariableInitializationStatement) {
            const vistmt = stmt as IRVariableInitializationStatement;

            const vdecltype = this.typeInfoManager.emitTypeAsStd(vistmt.vtype.tkeystr);
            const wval = this.emitIRSimpleExpression(vistmt.initexp, true);
            return `${vdecltype} ${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRVariableInitializationDirectInvokeStatement) {
            const vistmt = stmt as IRVariableInitializationDirectInvokeStatement;

            const vdecltype = this.typeInfoManager.emitTypeAsStd(vistmt.vtype.tkeystr);
            const wval = this.emitExpression(vistmt.initexp, true);
            return `${vdecltype} ${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRVariableInitializationDirectInvokeWithImplicitStatement) {
            const vistmt = stmt as IRVariableInitializationDirectInvokeWithImplicitStatement;

            const vdecltype = this.typeInfoManager.emitTypeAsStd(vistmt.vtype.tkeystr);
            const wval = this.emitExpression(vistmt.initexp, true);
            return `${vdecltype} ${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRVariableInitializationDirectConstructorStatement) {
            const vistmt = stmt as IRVariableInitializationDirectConstructorStatement;

            const vdecltype = this.typeInfoManager.emitTypeAsStd(vistmt.vtype.tkeystr);
            const wval = this.emitExpression(vistmt.initexp, true);
            return `${vdecltype} ${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRVariableInitializationDirectConstructorWithBoxStatement) {
            const vistmt = stmt as IRVariableInitializationDirectConstructorWithBoxStatement;

            const vdecltype = this.typeInfoManager.emitTypeAsStd(vistmt.vtype.tkeystr);
            const ctype = TransformCPPNameManager.convertTypeKey(vistmt.vtype.tkeystr); 
            const wval = this.emitExpression(vistmt.initexp, true);
            return `${vdecltype} ${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${ctype}{${wval}};`
        }
        else if(ttag === IRStatementTag.IRVariableAssignmentStatement) {
            const vistmt = stmt as IRVariableAssignmentStatement;

            const wval = this.emitIRSimpleExpression(vistmt.aexp, true);
            return `${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRVariableAssignmentDirectInvokeStatement) {
            const vistmt = stmt as IRVariableAssignmentDirectInvokeStatement;

            const wval = this.emitExpression(vistmt.aexp, true);
            return `${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRVariableAssignmentDirectInvokeWithImplicitStatement) {
            const vistmt = stmt as IRVariableAssignmentDirectInvokeWithImplicitStatement;

            const wval = this.emitExpression(vistmt.aexp, true);
            return `${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRVariableAssignmentDirectConstructorStatement) {
            const vistmt = stmt as IRVariableAssignmentDirectConstructorStatement;

            const wval = this.emitExpression(vistmt.aexp, true);
            return `${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${wval};`
        }
        else if(ttag === IRStatementTag.IRVariableAssignmentDirectConstructorWithBoxStatement) {
            const vistmt = stmt as IRVariableAssignmentDirectConstructorWithBoxStatement;

            const ctype = TransformCPPNameManager.convertTypeKey(vistmt.vtype.tkeystr); 
            const wval = this.emitExpression(vistmt.aexp, true);
            return `${TransformCPPNameManager.convertIdentifier(vistmt.vname)} = ${ctype}{${wval}};`
        }
        else if(ttag === IRStatementTag.IRUpdateLocalDirectStatement) {
            const uldstmt = stmt as IRUpdateLocalDirectStatement;
            const tlinfo = this.typeInfoManager.getTypeInfo(uldstmt.vtype.tkeystr);
            
            const aargs = uldstmt.aargs.map((arg) => this.emitIRSimpleExpression(arg, true));
            if(tlinfo.tag === LayoutTag.Value) {
                return `${TransformCPPNameManager.convertIdentifier(uldstmt.vname)} = {${aargs.join(", ")}};`;
            }
            else {
                const cce = TransformCPPNameManager.generateNameForConstructor(uldstmt.vtype.tkeystr);
                return `${TransformCPPNameManager.convertIdentifier(uldstmt.vname)} = ᐸRuntimeᐳ::${cce}_allocator.allocate(${aargs.join(", ")});`;
            }
        }
        else if(ttag === IRStatementTag.IRUpdateParamDirectStatement) {
            const updstmt = stmt as IRUpdateParamDirectStatement;
            const tlinfo = this.typeInfoManager.getTypeInfo(updstmt.vtype.tkeystr);
            
            const aargs = updstmt.aargs.map((arg) => this.emitIRSimpleExpression(arg, true));
            if(tlinfo.tag === LayoutTag.Value) {
                return `${TransformCPPNameManager.convertIdentifier(updstmt.vname)} = {${aargs.join(", ")}};`;
            }
            else {
                const cce = TransformCPPNameManager.generateNameForConstructor(updstmt.vtype.tkeystr);
                return `${TransformCPPNameManager.convertIdentifier(updstmt.vname)} = ᐸRuntimeᐳ::${cce}_allocator.allocate(${aargs.join(", ")});`;
            }
        }
        else if(ttag === IRStatementTag.IRConstructorGenerateDefaultFieldStatement) {
            const icgdf = stmt as IRConstructorGenerateDefaultFieldStatement;

            const ddf = TransformCPPNameManager.generateNameForFieldDefaultFunction(icgdf.enclosingtype.tkeystr, icgdf.fieldname, false);
            const cargs = icgdf.args.map((vv, ii) => this.emitIRSimpleExpression(vv, true));

            return `${this.typeInfoManager.emitTypeAsStd(icgdf.fieldtype.tkeystr)} ${TransformCPPNameManager.convertTempVariable(icgdf.tvar)} = ${ddf}(${cargs.join(", ")});`;
        }
        else if(ttag === IRStatementTag.IRReturnVoidSimpleStatement) {
            return "return;";
        }
        else if(ttag === IRStatementTag.IRReturnValueSimpleStatement) {
            const ires = stmt as IRReturnValueSimpleStatement;
            return `return ${this.emitIRSimpleExpression(ires.retexp, true)};`;
        }
        else if(ttag === IRStatementTag.IRReturnDirectInvokeStatement) {
            const ires = stmt as IRReturnDirectInvokeStatement;
            return `return ${this.emitExpression(ires.retexp, true)};`;
        }
        else if(ttag === IRStatementTag.IRReturnDirectInvokeImplicitsStatement) {
            const irdiiis = stmt as IRReturnDirectInvokeImplicitsStatement;
            return `return ${this.emitExpression(irdiiis.retexp, true)};`;
        }
        else if(ttag === IRStatementTag.IRReturnDirectConstructStatement) {
            const irdcs = stmt as IRReturnDirectConstructStatement;
            return `return ${this.emitExpression(irdcs.retexp, true)};`;
        }
        else if(ttag === IRStatementTag.IRReturnDirectConstructWithBoxStatement) {
            const irdcwbs = stmt as IRReturnDirectConstructWithBoxStatement;
            const ctype = TransformCPPNameManager.convertTypeKey(irdcwbs.totype.tkeystr); 
            return `return ${ctype}{${this.emitExpression(irdcwbs.retexp, true)}};`;
        }
        else if(ttag === IRStatementTag.IRVoidInvokeStatement) {
            const ivis = stmt as IRVoidInvokeStatement;
            
            return this.emitExpression(ivis.aexp, true) + ";";
        }
        else if(ttag === IRStatementTag.IRChkLogicImpliesShortCircuitStatement) {
            const icliss = stmt as IRChkLogicImpliesShortCircuitStatement;
            const bb = this.emitStatementList(icliss.rstmts, undefined, [`${TransformCPPNameManager.convertTempVariable(icliss.tvar)} = ${this.emitIRSimpleExpression(icliss.rexp, true)};`], undefined);
            return `Bool ${TransformCPPNameManager.convertTempVariable(icliss.tvar)} = TRUE; if(${this.emitIRSimpleExpression(icliss.lhs, true)}) ${bb}`;
        }
        else if(ttag === IRStatementTag.IRLogicConditionalStatement) {
            const ilcs = stmt as IRLogicConditionalStatement;
            const tb = this.emitStatementList(ilcs.truestmt, undefined, [`${TransformCPPNameManager.convertTempVariable(ilcs.tvar)} = ${this.emitIRSimpleExpression(ilcs.trueexp, true)};`], undefined);
            const fb = this.emitStatementList(ilcs.falsestmt, undefined, [`${TransformCPPNameManager.convertTempVariable(ilcs.tvar)} = ${this.emitIRSimpleExpression(ilcs.falseexp, true)};`], undefined);
            return `${this.typeInfoManager.emitTypeAsStd(ilcs.ttype.tkeystr)} ${TransformCPPNameManager.convertTempVariable(ilcs.tvar)}; if(${this.emitIRSimpleExpression(ilcs.condition, true)}) ${tb} else ${fb}`;
        }
        else if(ttag === IRStatementTag.IRErrorAdditionBoundsCheckStatement) {
            const ieabc = stmt as IRErrorAdditionBoundsCheckStatement;
            return `${RUNTIME_NAMESPACE}::X${ieabc.optypechk}::checkOverflowAddition(${this.emitIRSimpleExpression(ieabc.left, true)}, ${this.emitIRSimpleExpression(ieabc.right, true)}, "${ieabc.file}", ${ieabc.sinfo.line});`;
        }
        else if(ttag === IRStatementTag.IRErrorSubtractionBoundsCheckStatement) {
            const iesbc = stmt as IRErrorSubtractionBoundsCheckStatement;
            return `${RUNTIME_NAMESPACE}::X${iesbc.optypechk}::checkOverflowSubtraction(${this.emitIRSimpleExpression(iesbc.left, true)}, ${this.emitIRSimpleExpression(iesbc.right, true)}, "${iesbc.file}", ${iesbc.sinfo.line});`;
        }
        else if(ttag === IRStatementTag.IRErrorMultiplicationBoundsCheckStatement) {
            const iembc = stmt as IRErrorMultiplicationBoundsCheckStatement;
            return `${RUNTIME_NAMESPACE}::X${iembc.optypechk}::checkOverflowMultiplication(${this.emitIRSimpleExpression(iembc.left, true)}, ${this.emitIRSimpleExpression(iembc.right, true)}, "${iembc.file}", ${iembc.sinfo.line});`;
        }
        else if(ttag === IRStatementTag.IRErrorDivisionByZeroCheckStatement) {
            const iedzbc = stmt as IRErrorDivisionByZeroCheckStatement;
            return `${RUNTIME_NAMESPACE}::X${iedzbc.optypechk}::checkDivisionByZero(${this.emitIRSimpleExpression(iedzbc.right, true)}, "${iedzbc.file}", ${iedzbc.sinfo.line});`;
        }
        else if(ttag === IRStatementTag.IRErrorTypeAssertionCheckStatement) {
            const ietac = stmt as IRErrorTypeAssertionCheckStatement;
            return `${RUNTIME_NAMESPACE}::bsq_typeassert((bool)${this.emitIRSimpleExpression(ietac.typeok, false)}, "${ietac.file}", ${ietac.sinfo.line}, "Type assertion failed", "Type assertion failed");`;
        }
        else if(ttag === IRStatementTag.IRErrorExhaustiveStatement) {
            const iee = stmt as IRErrorExhaustiveStatement;
            return `${RUNTIME_NAMESPACE}::bsq_exhaustive("${iee.file}", ${iee.sinfo.line}, "Non-exhaustive match");`;
        }
        else if(ttag === IRStatementTag.IRTypeDeclSizeRangeCheckCStringStatement) {
            const itdsrcc = stmt as IRTypeDeclSizeRangeCheckCStringStatement;
            const strarg = this.emitIRImmediateExpression(itdsrcc.strexp);
            const loc = `"${itdsrcc.file}", ${itdsrcc.sinfo.line}`;
            if(itdsrcc.min !== undefined && itdsrcc.max !== undefined) {
                return `${RUNTIME_NAMESPACE}::XCString::checkSizeRange(${strarg}, (${this.emitIRImmediateExpression(itdsrcc.min)}).value, (${this.emitIRImmediateExpression(itdsrcc.max)}).value, ${loc});`;
            }
            else if(itdsrcc.min !== undefined) {
                return `${RUNTIME_NAMESPACE}::XCString::checkSizeMin(${strarg}, (${this.emitIRImmediateExpression(itdsrcc.min)}).value, ${loc});`;
            }
            else if(itdsrcc.max !== undefined) {
                return `${RUNTIME_NAMESPACE}::XCString::checkSizeMax(${strarg}, (${this.emitIRImmediateExpression(itdsrcc.max)}).value, ${loc});`
            }
            else {
                assert(false, "CPPEmitter: IRTypeDeclSizeRangeCheckCStringStatement with no min or max bound");
            }
        }
        else if(ttag === IRStatementTag.IRTypeDeclSizeRangeCheckUnicodeStringStatement) {
            const itdsrcu = stmt as IRTypeDeclSizeRangeCheckUnicodeStringStatement;
            const strarg = this.emitIRImmediateExpression(itdsrcu.strexp);
            const loc = `"${itdsrcu.file}", ${itdsrcu.sinfo.line}`;
            if(itdsrcu.min !== undefined && itdsrcu.max !== undefined) {
                return `${RUNTIME_NAMESPACE}::XString::checkSizeRange(${strarg}, (${this.emitIRImmediateExpression(itdsrcu.min)}).value, (${this.emitIRImmediateExpression(itdsrcu.max)}).value, ${loc});`;
            }
            else if(itdsrcu.min !== undefined) {
                return `${RUNTIME_NAMESPACE}::XString::checkSizeMin(${strarg}, (${this.emitIRImmediateExpression(itdsrcu.min)}).value, ${loc});`;
            }
            else if(itdsrcu.max !== undefined) {
                return `${RUNTIME_NAMESPACE}::XString::checkSizeMax(${strarg}, (${this.emitIRImmediateExpression(itdsrcu.max)}).value, ${loc});`;
            }
            else {
                assert(false, "CPPEmitter: IRTypeDeclSizeRangeCheckUnicodeStringStatement with no min or max bound");
            }
        }
        else if(ttag === IRStatementTag.IRTypeDeclFormatCheckCStringStatement) {
            const vvexp = stmt as IRTypeDeclFormatCheckCStringStatement;
            const reval = `${RUNTIME_NAMESPACE}::g_cregexs[${vvexp.re.regexID}]`;

            return `${RUNTIME_NAMESPACE}::XCString::checkFormat(${this.emitIRImmediateExpression(vvexp.strexp)}, ${reval}, "${vvexp.file}", ${vvexp.sinfo.line});`;
        }
        else if(ttag === IRStatementTag.IRTypeDeclFormatCheckUnicodeStringStatement) {
            const vvexp = stmt as IRTypeDeclFormatCheckUnicodeStringStatement;
            const reval = `${RUNTIME_NAMESPACE}::g_uregexs[${vvexp.re.regexID}]`;

            return `${RUNTIME_NAMESPACE}::XString::checkFormat(${this.emitIRImmediateExpression(vvexp.strexp)}, ${reval}, "${vvexp.file}", ${vvexp.sinfo.line});`;
        }
        else if(ttag === IRStatementTag.IRTypeDeclNumericRangeCheckStatement) {
            const inrcs = stmt as IRTypeDeclNumericRangeCheckStatement;
            const val = this.emitIRImmediateExpression(inrcs.numexp);
            const parts: string[] = [];
            if(inrcs.min !== undefined) {
                parts.push(`${RUNTIME_NAMESPACE}::bsq_invariant((bool)(${val} >= ${this.emitIRImmediateExpression(inrcs.min)}), "${inrcs.file}", ${inrcs.sinfo.line}, nullptr, "Value below range minimum ${this.emitIRImmediateExpression(inrcs.min).replace("_", "")}");`);
            }
            if(inrcs.max !== undefined) {
                parts.push(`${RUNTIME_NAMESPACE}::bsq_invariant((bool)(${val} <= ${this.emitIRImmediateExpression(inrcs.max)}), "${inrcs.file}", ${inrcs.sinfo.line}, nullptr, "Value above range maximum ${this.emitIRImmediateExpression(inrcs.max).replace("_", "")}");`);
            }
            return parts.join(" ");
        }
        else if(ttag === IRStatementTag.IRTypeDeclInvariantCheckStatement) {
            const itdics = stmt as IRTypeDeclInvariantCheckStatement;

            const invchk = `${TransformCPPNameManager.generateNameForInvariantFunction(itdics.tkey, itdics.invariantidx)}(${this.emitIRImmediateExpression(itdics.targetValue)})`;
            const dtag = itdics.diagnosticTag !== undefined ? `"${itdics.diagnosticTag}"` : "nullptr";
            return `ᐸRuntimeᐳ::bsq_invariant((bool)(${invchk}), "${itdics.file}", ${itdics.sinfo.line}, ${dtag}, "Failed Invariant");`;
        }
        else if(ttag === IRStatementTag.IREntityInvariantCheckStatement) {
            const iedics = stmt as IREntityInvariantCheckStatement;
            
            const args = iedics.args.map((arg) => this.emitIRImmediateExpression(arg));
            const invchk = `${TransformCPPNameManager.generateNameForInvariantFunction(iedics.tkey, iedics.invariantidx)}(${args.join(", ")})`;

            const dtag = iedics.diagnosticTag !== undefined ? `"${iedics.diagnosticTag}"` : "nullptr";
            return `ᐸRuntimeᐳ::bsq_invariant((bool)(${invchk}), "${iedics.file}", ${iedics.sinfo.line}, ${dtag}, "Failed Invariant");`;
        }
        else if(ttag === IRStatementTag.IRPreconditionCheckStatement) {
            const ipcs = stmt as IRPreconditionCheckStatement;

            const prechk = `${TransformCPPNameManager.generateNameForInvokePreconditionCheck(ipcs.ikey, ipcs.requiresidx)}(${ipcs.args.map((arg) => this.emitIRImmediateExpression(arg)).join(", ")})`
            const dtag = ipcs.diagnosticTag !== undefined ? `"${ipcs.diagnosticTag}"` : "nullptr";
            return `ᐸRuntimeᐳ::bsq_requires((bool)(${prechk}), "${ipcs.file}", ${ipcs.sinfo.line}, ${dtag}, "Failed Requires");`;
        }
        else if(ttag === IRStatementTag.IRPostconditionCheckStatement) {
            const ipcs = stmt as IRPostconditionCheckStatement;

            const postchk = `${TransformCPPNameManager.generateNameForInvokePostconditionCheck(ipcs.ikey, ipcs.ensuresidx)}(${ipcs.args.map((arg) => this.emitIRImmediateExpression(arg)).join(", ")})`
            const dtag = ipcs.diagnosticTag !== undefined ? `"${ipcs.diagnosticTag}"` : "nullptr";
            return `ᐸRuntimeᐳ::bsq_ensures((bool)(${postchk}), "${ipcs.file}", ${ipcs.sinfo.line}, ${dtag}, "Failed Ensures");`;
        }
        else if(ttag === IRStatementTag.IRAbortStatement) {
            const ias = stmt as IRAbortStatement;
            return `${RUNTIME_NAMESPACE}::bsq_abort("${ias.file}", ${ias.sinfo.line}, nullptr, nullptr);`;
        }
        else if(ttag === IRStatementTag.IRAssertStatement) {
            const ias = stmt as IRAssertStatement;
            return `${RUNTIME_NAMESPACE}::bsq_assert((bool)(${this.emitIRSimpleExpression(ias.cond, true)}), "${ias.file}", ${ias.sinfo.line}, nullptr, "Assertion Failed");`;
        }
        else if(ttag === IRStatementTag.IRDebugStatement) {
            const ids = stmt as IRDebugStatement;

            const tinfoname = `ᐸRuntimeᐳ::g_typeinfo_${TransformCPPNameManager.convertTypeKey(ids.oftype.tkeystr)}`;
            return `{ auto __val = ${this.emitIRSimpleExpression(ids.dbgexp, true)}; std::cout << "**DIAGNOSTIC**" << std::endl; ${tinfoname}.opdispatch.displayFp(&${tinfoname}, &__val, std::cout, std::nullopt); std::cout << std::endl; }`;
        }
        else {
            assert(false, `CPPEmitter: Unsupported IR atomic statement type -- ${stmt.constructor.name}`);
        }
    }

    private emitIRSimpleIfStatement(ifstmt: IRSimpleIfStatement, isfinal: boolean, indent: string | undefined): string {
        const ttest = this.emitIRSimpleExpression(ifstmt.cond, true);

        const bindent = indent !== undefined ? indent + "    " : undefined;
        const tbody = this.emitStatementList(ifstmt.tblock.statements, undefined, undefined, bindent);

        return `if(${ttest}) ${tbody}${isfinal ? "" : "\n"}`;
    }

    private emitIRSimpleIfElseStatement(ifstmt: IRSimpleIfElseStatement, isfinal: boolean, indent: string | undefined): string {
        const ttest = this.emitIRSimpleExpression(ifstmt.cond, true);

        const bindent = indent !== undefined ? indent + "    " : undefined;
        const tbody = this.emitStatementList(ifstmt.tblock.statements, undefined, undefined, bindent);
        const fbody = this.emitStatementList(ifstmt.eblock.statements, undefined, undefined, bindent);

        let ichk = " ";
        if(indent !== undefined) {
            ichk = `\n${bindent}`;
        }

        return `if(${ttest}) ${tbody}${ichk}else ${fbody}${isfinal ? "" : "\n"}`;
    }

    private emitIRMatchExactStatement(mstmt: IRMatchExactStatement, isfinal: boolean, indent: string | undefined): string {
        const sval = this.emitIRImmediateExpression(mstmt.sval);
        const svaltypeinfo = this.typeInfoManager.getTypeInfo(mstmt.svaltype.tkeystr);

        const bindent = indent !== undefined ? indent + "    " : undefined;
        const findent = indent !== undefined ? "\n" + bindent : undefined;
        
        let ichk = " ";
        if(indent !== undefined) {
            ichk = `\n${bindent}`;
        }

        const ops = mstmt.matchflow.map((mf, ii) => {
            let chk: string;
            if(mf.mtype === undefined || ii === mstmt.matchflow.length - 1) {
                chk = 'default:';
            }
            else {
                const tinfo = this.typeInfoManager.getTypeInfo(mf.mtype.tkeystr);
                chk = `case ${tinfo.bsqtypeid} /** ${tinfo.tkey} **/:`;
            }
            
            const suffix = mf.value.isTerminalStatement() ? undefined : ["break;"];
            const body = this.emitStatementList(mf.value.statements, undefined, suffix, bindent);
            return `${ichk}${chk} ${body}`;
        });

        var typeidextract: string;
        if(!(mstmt.svaltype instanceof IRNominalTypeSignature)) {
            typeidextract = `${svaltypeinfo.bsqtypeid} /** ${mstmt.svaltype.tkeystr} **/`;
        }
        else {
            const stdecl = this.irasm.alltypes.get(mstmt.svaltype.tkeystr);
            if(stdecl instanceof IROptionTypeDecl) {
                typeidextract = `${sval}.typeinfo->bsqtypeid`;
            }
            else if(stdecl instanceof IRResultTypeDecl) {
                assert(false, "CPPEmitter: need to implement match exact statement typeid extraction for result types");
            }
            else if(stdecl instanceof IRAPIResultTypeDecl) {
                assert(false, "CPPEmitter: need to implement match exact statement typeid extraction for API result types");
            }
            else {
                if((stdecl instanceof IRAbstractEntityTypeDecl)) {
                    typeidextract = `${svaltypeinfo.bsqtypeid} /** ${mstmt.svaltype.tkeystr} **/`;
                }
                else {
                    typeidextract = `${sval}.uval.typeinfo->bsqtypeid`;
                }
            }
        }

        return `switch(${typeidextract}) {${ops.join("")}${findent}}${isfinal ? "" : "\n"}`;
    }

    private emitIRMatchGeneralStatement(mstmt: IRMatchGeneralStatement, isfinal: boolean, indent: string | undefined): string {
        const sval = this.emitIRImmediateExpression(mstmt.sval);
        const svaltypemgr = TransformCPPNameManager.generateTypeInfoNameForTypeKey(mstmt.svaltype.tkeystr);
                
        const bindent = indent !== undefined ? indent + "    " : undefined;
        
        let ichk = " ";
        if(indent !== undefined) {
            ichk = `\n${bindent}`;
        }

        var typeidextract: string;
        if(!(mstmt.svaltype instanceof IRNominalTypeSignature)) {
            typeidextract = `&${svaltypemgr}`;
        }
        else {
            const stdecl = this.irasm.alltypes.get(mstmt.svaltype.tkeystr);
            if(stdecl instanceof IROptionTypeDecl) {
                typeidextract = `${sval}.typeinfo`;
            }
            else if(stdecl instanceof IRResultTypeDecl) {
                assert(false, "CPPEmitter: need to implement match exact statement typeid extraction for result types");
            }
            else if(stdecl instanceof IRAPIResultTypeDecl) {
                assert(false, "CPPEmitter: need to implement match exact statement typeid extraction for API result types");
            }
            else {
                if((stdecl instanceof IRAbstractEntityTypeDecl)) {
                    typeidextract = `&${svaltypemgr}`;
                }
                else {
                    typeidextract = `${sval}.uval.typeinfo`;
                }
            }
        }

        const ops = mstmt.matchflow.map((mf, ii) => {
            let chk: string;
            if(mf.mtype === undefined || ii === mstmt.matchflow.length - 1) {
                chk = 'else';
            }
            else {
                const mftinfo = this.irasm.alltypes.get(mf.mtype.tkeystr) as IRAbstractNominalTypeDecl;
                const ttmgr = TransformCPPNameManager.generateTypeInfoNameForTypeKey(mf.mtype.tkeystr);

                let cop: string;
                if((mftinfo instanceof IRAbstractEntityTypeDecl)) {
                    cop = `${typeidextract} == &${ttmgr}`;
                }
                else {
                    cop = `${RUNTIME_NAMESPACE}::isSubtypeOf(${typeidextract}, &${ttmgr})`;
                }

                chk = `${ii !== 0 ? "else " : ""}if(${cop})`;
            }
            
            const body = this.emitStatementList(mf.value.statements, undefined, undefined, bindent);
            return `${ii !== 0 ? ichk : ""}${chk} ${body}`;
        });

        return `${ops.join("")}${isfinal ? "" : "\n"}`;
    }

    private emitBlockStatementInline(stmt: IRBlockStatement, prefx: string[] | undefined, postfix: string[] | undefined, indent: string | undefined): string {
        return this.emitStatementList(stmt.statements, prefx, postfix, indent);
    }

    private emitStatement(stmt: IRStatement, isfinal: boolean, indent: string | undefined): string {
        if(stmt instanceof IRAtomicStatement) {
            return this.emitAtomicStatement(stmt);
        }
        else if(stmt instanceof IRSimpleIfStatement) {
            return this.emitIRSimpleIfStatement(stmt, isfinal, indent);
        }
        else if(stmt instanceof IRSimpleIfElseStatement) {
            return this.emitIRSimpleIfElseStatement(stmt, isfinal, indent);
        }
        else if(stmt instanceof IRMatchExactStatement) {
            return this.emitIRMatchExactStatement(stmt, isfinal, indent);
        }
        else if(stmt instanceof IRMatchGeneralStatement) {
            return this.emitIRMatchGeneralStatement(stmt, isfinal, indent);
        }
        else if(stmt instanceof IRBlockStatement) {
            return this.emitBlockStatementInline(stmt, undefined, undefined, indent + "    ");
        }
        else {
            assert(false, `CPPEmitter: Unsupported IR statement type -- ${stmt.constructor.name}`);
        }
    }

    private emitStatementList(stmts: IRStatement[], prefx: string[] | undefined, postfix: string[] | undefined, indent: string | undefined): string {
        const slstrs = stmts.map((stmt, ii) => this.emitStatement(stmt, postfix === undefined && ii === stmts.length - 1, indent));
        const stmtstrs = (prefx !== undefined || postfix !== undefined) ? [...(prefx || []), ...slstrs, ...(postfix || [])] : slstrs;

        if(indent === undefined) {
            return stmtstrs.join(" ");
        }
        else {
            const bindent = indent + "    ";
            return `{\n${stmtstrs.map((s) => bindent + s).join("\n")}\n${indent}}`;
        }
    }

    /*
    private emitBlockStatement(stmts: IRBlockStatement, indent: string | undefined): string {
        return this.emitStatementList(stmts.statements, undefined, undefined, indent);
    }
    */

    private getParamInforForLambda(invk: IRInvokeDecl, lname: string): [string, boolean, string, string] {
        const lparam = invk.params.find((p) => p.name === lname) as IRInvokeParameterDecl;
        const lpptype = this.irasm.alllambdas.get(lparam.type.tkeystr) as IRLambdaParameterPackDecl;

        const fikey = lpptype.invtrgt;
        const ll = this.irasm.invokes.find((inv) => inv.ikey === fikey) as IRInvokeDecl;
        const llpp = ll.params.slice(1).map((p) => this.typeInfoManager.emitTypeAsParameter(p.type.tkeystr, p.pkind !== undefined, false) + " " + TransformCPPNameManager.convertIdentifier(p.name)) as string[];
        const llppargs = ll.params.slice(1).map((p) => TransformCPPNameManager.convertIdentifier(p.name)).join(", ");

        return [
            TransformCPPNameManager.convertInvokeKey(fikey), 
            ll.body.isSimpleBody(),
            `${llpp.join(", ")}`, 
            `${llppargs}`
        ];
    }

    private emitBuiltinBody(invk: IRInvokeDecl, body: IRBuiltinBody, indent: string | undefined): string {
        let prestr = "";
        let bstr: string;

        if(body.builtin === "bool_to_cstring") {
            bstr = `(bool)(b.value) ? ᐸRuntimeᐳ::XCString::mk("true", 4) : ᐸRuntimeᐳ::XCString::mk("false", 5)`;
        }
        else if(body.builtin === "nat_to_cstring") {
            bstr = `ᐸRuntimeᐳ::XCString::natToCString(n.value)`;
        }
        else if(body.builtin === "int_to_cstring") {
            bstr = `ᐸRuntimeᐳ::XCString::intToCString(i.value)`;
        }
        else if(body.builtin === "chk_nat_to_cstring") {
            bstr = `!n.isBottom() ? ᐸRuntimeᐳ::XCString::chkNatToCString(n.value) : ᐸRuntimeᐳ::XCString::mk("ChkNat::npos", 12)`;
        }
        else if(body.builtin === "chk_int_to_cstring") {
            bstr = `!i.isBottom() ? ᐸRuntimeᐳ::XCString::chkIntToCString(i.value) : ᐸRuntimeᐳ::XCString::mk("ChkInt::npos", 12)`;
        }
        else if(body.builtin === "float_to_cstring") {
            bstr = `ᐸRuntimeᐳ::XCString::floatToCString(f.value)`;
        }
        else if(body.builtin === "bool_to_string") {
            bstr = `(bool)(b.value) ? ᐸRuntimeᐳ::XString::mk(U"true", 4) : ᐸRuntimeᐳ::XString::mk(U"false", 5)`;
        }
        else if(body.builtin === "nat_to_string") {
            bstr = `ᐸRuntimeᐳ::XString::natToString(n.value)`;
        }
        else if(body.builtin === "int_to_string") {
            bstr = `ᐸRuntimeᐳ::XString::intToString(i.value)`;
        }
        else if(body.builtin === "chk_nat_to_string") {
            bstr = `!n.isBottom() ? ᐸRuntimeᐳ::XString::chkNatToString(n.value) : ᐸRuntimeᐳ::XString::mk(U"ChkNat::npos", 12)`;
        }
        else if(body.builtin === "chk_int_to_string") {
            bstr = `!i.isBottom() ? ᐸRuntimeᐳ::XString::chkIntToString(i.value) : ᐸRuntimeᐳ::XString::mk(U"ChkInt::npos", 12)`;
        }
        else if(body.builtin === "float_to_string") {
            bstr = `ᐸRuntimeᐳ::XString::floatToString(f.value)`;
        }
        else if(body.builtin === "nat_pow") {
            bstr = `ᐸRuntimeᐳ::integerPower<ᐸRuntimeᐳ::XNat, int64_t>(x, y)`;
        }
        else if(body.builtin === "int_pow") {
            bstr = `ᐸRuntimeᐳ::integerPower<ᐸRuntimeᐳ::XInt, int64_t>(x, y)`;
        }
        else if(body.builtin === "float_is_safe_convert_into") {
            const intotype = body.biterms.find((bt) => bt[0] === "T") as [string, IRTypeSignature];
            bstr = `ᐸRuntimeᐳ::XFloat::isSafeConvertInto<${TransformCPPNameManager.convertTypeKey(intotype[1].tkeystr)}>(f)`;
        }
        else if(body.builtin === "float_from_nat") {
            bstr = "ᐸRuntimeᐳ::XFloat{static_cast<double>(n.value)}";
        }
        else if(body.builtin === "float_safe_convert_into") {
            const intotype = body.biterms.find((bt) => bt[0] === "T") as [string, IRTypeSignature];
            bstr = `ᐸRuntimeᐳ::XFloat::doSafeConvertInto<${TransformCPPNameManager.convertTypeKey(intotype[1].tkeystr)}>(f)`;
        }
        else if(body.builtin === "float_sqrt") {
            bstr = "ᐸRuntimeᐳ::XFloat{std::sqrt(v.value)}"
        }
        else if(body.builtin === "float_pow") {
            prestr = 'auto pp = std::pow(x.value, y.value); if(!ᐸRuntimeᐳ::XFloat::isValidFloat(pp)) [[unlikely]] { ᐸRuntimeᐳ::bsq_handle_error("internal code", 0, ᐸRuntimeᐳ::ErrorKind::NumericBounds, nullptr, "Float power bounds"); }';
            bstr = 'ᐸRuntimeᐳ::XFloat{pp}';
        }
        else if(body.builtin === "cstring_empty") {
            bstr = "ᐸRuntimeᐳ::XBool::from(s.empty())";
        }
        else if(body.builtin === "cstring_size") {
            bstr = "ᐸRuntimeᐳ::XNat{(int64_t)s.size()}";
        }
        else if(body.builtin === "cstring_startswith") {
            const intotype = body.biterms.find((bt) => bt[0] === "P") as [string, IRTypeSignature];
            if(intotype[1].tkeystr === "CRegex") {
                bstr = `s.startsWith(ᐸRuntimeᐳ::g_cregexs[prefix.regexid])`;
            }
            else {
                //simple char and string
                bstr = "s.startsWith(prefix)";
            }
        }
        else if(body.builtin === "cstring_endswith") {
            const intotype = body.biterms.find((bt) => bt[0] === "P") as [string, IRTypeSignature];
            if(intotype[1].tkeystr === "CRegex") {
                bstr = `s.endsWith(ᐸRuntimeᐳ::g_cregexs[suffix.regexid])`;
            }
            else {
                //simple char and string
                bstr = "s.endsWith(suffix)";
            }
        }
        else if(body.builtin === "cstring_append") {
            bstr = "s1.append(s2)";
        }
        else if(body.builtin === "cstring_split") {
            const intotype = body.biterms.find((bt) => bt[0] === "P") as [string, IRTypeSignature];
            const rtype = TransformCPPNameManager.convertTypeKey(invk.resultType.tkeystr);
            if(intotype[1].tkeystr === "CChar") {
                bstr = `ᐸRuntimeᐳ::XListOps::splitStrsChar<ᐸRuntimeᐳ::XCChar, ᐸRuntimeᐳ::XCString, ${rtype}>(s, separator, (bool)trim, bool(dropempty))`;
            }
            else if(intotype[1].tkeystr === "CString") {
                bstr = `ᐸRuntimeᐳ::XListOps::splitStrsString<ᐸRuntimeᐳ::XCChar, ᐸRuntimeᐳ::XCString, ${rtype}>(s, separator, (bool)trim, bool(dropempty))`;
            }
            else {
                const reop = "[separator](auto curr, auto end) { boost::match_results<decltype(curr)> mm; return boost::regex_search(curr, end, mm, ᐸRuntimeᐳ::g_cregexs[separator.regexid]) ? std::make_pair(mm[0].first, (size_t)std::distance(mm[0].first, mm[0].second)) : std::make_pair(end, (size_t)0); }";
                bstr = `ᐸRuntimeᐳ::XListOps::splitStrsRegex<ᐸRuntimeᐳ::XCString, ${rtype}>(s, (bool)trim, bool(dropempty), ${reop})`;
            }
        }
        else if(body.builtin === "cstring_trim") {
            bstr = "s.trim(trimFront, trimBack)";
        }
        else if(body.builtin === "cstring_to_bytebuffer") {
            bstr = "ᐸRuntimeᐳ::XCString::toByteBuffer(s)";
        }
        else if(body.builtin === "cstring_from_bytebuffer") {
            bstr = "ᐸRuntimeᐳ::XCString::fromByteBuffer(bb, result)";
        }
        else if(body.builtin === "string_empty") {
            bstr = "ᐸRuntimeᐳ::XBool::from(s.empty())";
        }
        else if(body.builtin === "string_size") {
            bstr = "ᐸRuntimeᐳ::XNat{(int64_t)s.size()}";
        }
        else if(body.builtin === "string_utf8bytes") {
            bstr = "ᐸRuntimeᐳ::XNat{s.utf8bytes()}";
        }
        else if(body.builtin === "string_startswith") {
            const intotype = body.biterms.find((bt) => bt[0] === "P") as [string, IRTypeSignature];
            if(intotype[1].tkeystr === "Regex") {
                bstr = `s.startsWith(ᐸRuntimeᐳ::g_uregexs[prefix.regexid])`;
            }
            else {
                //simple char and string
                bstr = "s.startsWith(prefix)";
            }
        }
        else if(body.builtin === "string_endswith") {
            const intotype = body.biterms.find((bt) => bt[0] === "P") as [string, IRTypeSignature];
            if(intotype[1].tkeystr === "Regex") {
                bstr = `s.endsWith(ᐸRuntimeᐳ::g_uregexs[suffix.regexid])`;
            }
            else {
                //simple char and string
                bstr = "s.endsWith(suffix)";
            }
        }
        else if(body.builtin === "string_append") {
            bstr = "s1.append(s2)";
        }
        else if(body.builtin === "string_split") {
            const intotype = body.biterms.find((bt) => bt[0] === "P") as [string, IRTypeSignature];
            const rtype = TransformCPPNameManager.convertTypeKey(invk.resultType.tkeystr);
            if(intotype[1].tkeystr === "UnicodeChar") {
                bstr = `ᐸRuntimeᐳ::XListOps::splitStrsChar<ᐸRuntimeᐳ::XUnicodeChar, ᐸRuntimeᐳ::XString, ${rtype}>(s, separator, (bool)trim, bool(dropempty))`;
            }
            else if(intotype[1].tkeystr === "String") {
                bstr = `ᐸRuntimeᐳ::XListOps::splitStrsString<ᐸRuntimeᐳ::XUnicodeChar, ᐸRuntimeᐳ::XString, ${rtype}>(s, separator, (bool)trim, bool(dropempty))`;
            }
            else {
                const reop = "[separator](auto curr, auto end) { boost::match_results<decltype(curr)> mm; return boost::u32regex_search(curr, end, mm, ᐸRuntimeᐳ::g_uregexs[separator.regexid]) ? std::make_pair(mm[0].first, (size_t)std::distance(mm[0].first, mm[0].second)) : std::make_pair(end, (size_t)0); }";
                bstr = `ᐸRuntimeᐳ::XListOps::splitStrsRegex<ᐸRuntimeᐳ::XString, ${rtype}>(s, (bool)trim, bool(dropempty), ${reop})`;
            }
        }
        else if(body.builtin === "string_trim") {
            bstr = "s.trim(trimFront, trimBack)";
        }
        else if(body.builtin === "string_to_cstring") {
            bstr = "ᐸRuntimeᐳ::XString::toCString(s, result)";
        }
        else if(body.builtin === "string_from_cstring") {
            bstr = "ᐸRuntimeᐳ::XString::fromCString(s)";
        }
        else if(body.builtin === "string_to_bytebuffer") {
            bstr = "ᐸRuntimeᐳ::XString::toByteBuffer(s)";
        }
        else if(body.builtin === "string_from_bytebuffer") {
            bstr = "ᐸRuntimeᐳ::XString::fromByteBuffer(bb, result)";
        }
        else if(body.builtin === "list_range_nat") {
            const rtype = this.typeInfoManager.getTypeInfo(invk.resultType.tkeystr);
            bstr = `ᐸRuntimeᐳ::XListOps::fromRange<Nat, ${rtype.bsqtypeid}>(start.value, end.value, step.value, (bool)inclusive.value)`;
        }
        else if(body.builtin === "list_range_int") {
            const rtype = this.typeInfoManager.getTypeInfo(invk.resultType.tkeystr);
            bstr = `ᐸRuntimeᐳ::XListOps::fromRange<Int, ${rtype.bsqtypeid}>(start.value, end.value, step.value, (bool)inclusive.value)`;
        }
        else if(body.builtin === "list_zip") {
            const jtype = body.biterms.find((bt) => bt[0] === "J") as [string, IRTypeSignature];
            const rtype = this.typeInfoManager.getTypeInfo(invk.resultType.tkeystr);
            bstr = `ᐸRuntimeᐳ::XListOps::zip<${this.typeInfoManager.emitTypeAsStd(jtype[1].tkeystr)}, ${rtype.bsqtypeid}>(l1, l2, ssize.value)`;
        }
        else if(body.builtin === "list_empty") {
            bstr = "ᐸRuntimeᐳ::XBool::from(l.empty())";
        }
        else if(body.builtin === "list_size") {
            bstr = "ᐸRuntimeᐳ::XNat{(int64_t)l.size()}";
        }
        else if(body.builtin === "list_front") {
            bstr = "l.getFront()";
        }
        else if(body.builtin === "list_back") {
            bstr = "l.getBack()";
        }
        else if(body.builtin === "list_get") {
            bstr = "l.get(idx.value)";
        }
        else if(body.builtin === "list_pushfront") {
            bstr = "l.pushFront(v)";
        }
        else if(body.builtin === "list_pushfront_ref") {
            bstr = "l = l.pushFront(v)";
        }
        else if(body.builtin === "list_pushback") {
            bstr = "l.pushBack(v)";
        }
        else if(body.builtin === "list_pushback_ref") {
            bstr = "l = l.pushBack(v)";
        }
        else if(body.builtin === "list_insert") {
            bstr = "l.insert(idx.value, v)";
        }
        else if(body.builtin === "list_insert_ref") {
            bstr = "l = l.insert(idx.value, v)";
        }
        else if(body.builtin === "list_set") {
            bstr = "l.set(idx.value, v)";
        }
        else if(body.builtin === "list_set_ref") {
            bstr = "l = l.set(idx.value, v)";
        }
        else if(body.builtin === "list_deletefront") {
            bstr = "l.deleteFront()";
        }
        else if(body.builtin === "list_deletefront_ref") {
            bstr = "l = l.deleteFront()";
        }
        else if(body.builtin === "list_deleteback") {
            bstr = "l.deleteBack()";
        }
        else if(body.builtin === "list_deleteback_ref") {
            bstr = "l = l.deleteBack()";
        }
        else if(body.builtin === "list_append") {
            bstr = "l1.append(l2)";
        }
        else if(body.builtin === "list_contains") {
            bstr = "l.contains(v)";
        }
        else if(body.builtin === "list_find_cond") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "p");
            bstr = `l.find<${isSimple}>([&ᐸclosureᐳ = p](${params}){ return (bool)${fn}(ᐸclosureᐳ, ${args}); }, res)`;
        }
        else if(body.builtin === "list_find_index_cond") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "p");
            bstr = `l.findIndex<${isSimple}>([&ᐸclosureᐳ = p](${params}){ return (bool)${fn}(ᐸclosureᐳ, ${args}); }, res)`;
        }
        else if(body.builtin === "list_find_index_cond") {
            assert(false, "Not implemented -- list_find_index_cond");
        }
        else if(body.builtin === "list_allof") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "p");
            bstr = `l.allOf<${isSimple}>([&ᐸclosureᐳ = p](${params}){ return (bool)${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_noneof") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "p");
            bstr = `l.noneOf<${isSimple}>([&ᐸclosureᐳ = p](${params}){ return (bool)${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_someof") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "p");
            bstr = `l.someOf<${isSimple}>([&ᐸclosureᐳ = p](${params}){ return (bool)${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_map") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "f");
            const utype = body.biterms.find((bt) => bt[0] === "U") as [string, IRTypeSignature];
            const ptid = this.typeInfoManager.getTypeInfo(invk.resultType.tkeystr).bsqtypeid;
            bstr = `l.map<${isSimple}, ${this.typeInfoManager.emitTypeAsStd(utype[1].tkeystr)}, ${ptid}>([&ᐸclosureᐳ = f](${params}){ return ${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_mapidx") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "f");
            const utype = body.biterms.find((bt) => bt[0] === "U") as [string, IRTypeSignature];
            const ptid = this.typeInfoManager.getTypeInfo(invk.resultType.tkeystr).bsqtypeid;
            bstr = `l.mapIdx<${isSimple}, ${this.typeInfoManager.emitTypeAsStd(utype[1].tkeystr)}, ${ptid}>([&ᐸclosureᐳ = f](${params}){ return ${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_filter") {
            const [pred, isSimple, params, args] = this.getParamInforForLambda(invk, "p");
            bstr = `l.filter<${isSimple}>([&ᐸclosureᐳ = p](${params}){ return (bool)${pred}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_filtermap") {
            const [pred, isSimplePred, paramsPred, argsPred] = this.getParamInforForLambda(invk, "p");
            const [fn, isSimpleFn, paramsFn, argsFn] = this.getParamInforForLambda(invk, "f");

            const utype = body.biterms.find((bt) => bt[0] === "U") as [string, IRTypeSignature];
            const ptid = this.typeInfoManager.getTypeInfo(invk.resultType.tkeystr).bsqtypeid;
            bstr = `l.filtermap<${isSimplePred} & ${isSimpleFn}, ${this.typeInfoManager.emitTypeAsStd(utype[1].tkeystr)}, ${ptid}>([&ᐸclosurepᐳ = p](${paramsPred}){ return (bool)${pred}(ᐸclosurepᐳ, ${argsPred}); }, [&ᐸclosurefᐳ = f](${paramsFn}){ return ${fn}(ᐸclosurefᐳ, ${argsFn}); })`;
        }
        else if(body.builtin === "list_min") {
            const mtype = this.typeInfoManager.emitTypeAsParameter(invk.resultType.tkeystr, false, false);
            bstr = `l.minfun<true>([](${mtype} a, ${mtype} b){ return (bool)(a < b); })`;
        }
        else if(body.builtin === "list_minfun") {
            const [cmp, isSimple, params, args] = this.getParamInforForLambda(invk, "cmp");
            bstr = `l.minfun<${isSimple}>([&ᐸclosureᐳ = cmp](${params}){ return (bool)${cmp}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_max") {
            const mtype = this.typeInfoManager.emitTypeAsParameter(invk.resultType.tkeystr, false, false);
            bstr = `l.maxfun<true>([](${mtype} a, ${mtype} b){ return (bool)(a < b); })`;
        }
        else if(body.builtin === "list_maxfun") {
            const [cmp, isSimple, params, args] = this.getParamInforForLambda(invk, "cmp");
            bstr = `l.maxfun<${isSimple}>([&ᐸclosureᐳ = cmp](${params}){ return (bool)${cmp}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_sum") {
            bstr = `l.sum()`
        }
        else if(body.builtin === "list_sumprefix") {
            bstr = `l.sumprefix()`
        }
        else if(body.builtin === "list_sumfun") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "op");
            bstr = `l.reduce_bin<${isSimple}>(init, [&ᐸclosureᐳ = op](${params}){ return ${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_reducefun") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "op");
            bstr = `l.reduce_std<${isSimple}>(init, [&ᐸclosureᐳ = op](${params}){ return ${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_refducefun") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "op");
            bstr = `l.reduce_envref<${isSimple}>(ev, [&ᐸclosureᐳ = op](${params}){ ${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_refreducefun") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "op");
            bstr = `l.reduce_full<${isSimple}>(ev, init, [&ᐸclosureᐳ = op](${params}){ return ${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_transducefun") {
            const [fn, isSimple, params, args] = this.getParamInforForLambda(invk, "op");
            const etype = body.biterms.find((bt) => bt[0] === "E") as [string, IRTypeSignature];
            const utype = body.biterms.find((bt) => bt[0] === "U") as [string, IRTypeSignature];
            const ptid = this.typeInfoManager.getTypeInfo(invk.resultType.tkeystr).bsqtypeid;
            bstr = `l.transduce<${isSimple}, ${this.typeInfoManager.emitTypeAsStd(etype[1].tkeystr)}, ${this.typeInfoManager.emitTypeAsStd(utype[1].tkeystr)}, ${ptid}>(ev, [&ᐸclosureᐳ = op](${params}){ return ${fn}(ᐸclosureᐳ, ${args}); })`;
        }
        else if(body.builtin === "list_mapreducefun") {
            const [ffn, fisSimple, fparams, fargs] = this.getParamInforForLambda(invk, "f");
            const [opfn, opisSimple, opparams, opargs] = this.getParamInforForLambda(invk, "op");
            const utype = body.biterms.find((bt) => bt[0] === "U") as [string, IRTypeSignature];
            bstr = `l.mapreduce<${fisSimple} & ${opisSimple}, ${this.typeInfoManager.emitTypeAsStd(utype[1].tkeystr)}>(init, [&ᐸclosurefᐳ = f](${fparams}){ return ${ffn}(ᐸclosurefᐳ, ${fargs}); }, [&ᐸclosureopᐳ = op](${opparams}){ return ${opfn}(ᐸclosureopᐳ, ${opargs}); })`;
        }
        else if(body.builtin === "list_mapreducefunidx") {
            const [ffn, fisSimple, fparams, fargs] = this.getParamInforForLambda(invk, "f");
            const [opfn, opisSimple, opparams, opargs] = this.getParamInforForLambda(invk, "op");
            const utype = body.biterms.find((bt) => bt[0] === "U") as [string, IRTypeSignature];
            bstr = `l.mapreduceidx<${fisSimple} & ${opisSimple}, ${this.typeInfoManager.emitTypeAsStd(utype[1].tkeystr)}>(init, [&ᐸclosurefᐳ = f](${fparams}){ return ${ffn}(ᐸclosurefᐳ, ${fargs}); }, [&ᐸclosureopᐳ = op](${opparams}){ return ${opfn}(ᐸclosureopᐳ, ${opargs}); })`;
        }
        else if(body.builtin === "list_combinefun") {
            const [opfn, opisSimple, opparams, opargs] = this.getParamInforForLambda(invk, "op");
            bstr = `l.combine<${opisSimple}>(empty, [&ᐸclosureᐳ = op](${opparams}){ return ${opfn}(ᐸclosureᐳ, ${opargs}); })`;
        }
        else if(body.builtin === "algo_for") {
            const [fn] = this.getParamInforForLambda(invk, "op");
            prestr = `auto sp = s; for(Nat i = low; i < high; i = i + 1_n) { sp = ${fn}(op, sp, i); }`;
            bstr = "sp";
        }
        else if(body.builtin === "algo_while") {
            const [g] = this.getParamInforForLambda(invk, "guard");
            const [fn] = this.getParamInforForLambda(invk, "op");
            prestr = `auto sp = s; while(${g}(guard, sp)) { sp = ${fn}(op, s); }`;
            bstr = "s";
        }
        else if(body.builtin === "set_empty") {
            bstr = "ᐸRuntimeᐳ::XBool::from(s.empty())";
        }
        else if(body.builtin === "set_size") {
            bstr = "ᐸRuntimeᐳ::XNat{(int64_t)s.size()}";
        }
        else if(body.builtin === "set_has") {
            bstr = "ᐸRuntimeᐳ::XBool::from(s.has(k))";
        }
        else if(body.builtin === "set_insert") {
            bstr = "s.insert(k)";
        }
        else if(body.builtin === "set_insert_ref") {
            bstr = "s = s.insert(k)";
        }
        else if(body.builtin === "set_remove") {
            bstr = "s.remove(k)";
        }
        else if(body.builtin === "set_remove_ref") {
            bstr = "s = s.remove(k)";
        }
        else if(body.builtin === "set_reset_ref") {
            bstr = `s = ${TransformCPPNameManager.generateNameForConstructor(invk.params[0].type.tkeystr)}{}`; 
        }
        else if(body.builtin === "set_union") {
            bstr = `${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::setunion(s1, s2)`;
        }
        else if(body.builtin === "set_intersection") {
            bstr = `${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::setintersection(s1, s2)`;
        }
        else if(body.builtin === "set_difference") {
            bstr = `${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::setdifference(s1, s2)`;
        }
        else if(body.builtin === "set_union_ref") {
            bstr = `s1 = ${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::setunion(s1, s2)`;
        }
        else if(body.builtin === "set_intersection_ref") {
            bstr = `s1 = ${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::setintersection(s1, s2)`;
        }
        else if(body.builtin === "set_difference_ref") {
            bstr = `s1 = ${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::setdifference(s1, s2)`;
        }
        else if(body.builtin === "map_empty") {
            bstr = "ᐸRuntimeᐳ::XBool::from(m.empty())";
        }
        else if(body.builtin === "map_size") {
            bstr = "ᐸRuntimeᐳ::XNat{(int64_t)m.size()}";
        }
        else if(body.builtin === "map_min") {
            bstr = "m.getMin()";
        }
        else if(body.builtin === "map_max") {
            bstr = "m.getMax()";
        }
        else if(body.builtin === "map_has") {
            bstr = "ᐸRuntimeᐳ::XBool::from(m.has(k))";
        }
        else if(body.builtin === "map_get") {
            bstr = "m.get(k)";
        }
        else if(body.builtin === "map_insert") {
            bstr = "m.insert(k, v)";
        }
        else if(body.builtin === "map_insert_ref") {
            bstr = "m = m.insert(k, v)";
        }
        else if(body.builtin === "map_remove") {
            bstr = "m.remove(k)";
        }
        else if(body.builtin === "map_remove_ref") {
            bstr = "m = m.remove(k)";
        }
        else if(body.builtin === "map_resetref") {
            bstr = `m = ${TransformCPPNameManager.generateNameForConstructor(invk.params[0].type.tkeystr)}{}`; 
        }
        else if(body.builtin === "map_keylist") {
            bstr = `m.keylist<${this.typeInfoManager.emitTypeAsStd(invk.resultType.tkeystr)}>()`;
        }
        else if(body.builtin === "map_keyset") {
            bstr = `m.keyset<${this.typeInfoManager.emitTypeAsStd(invk.resultType.tkeystr)}>()`;
        }
        else if(body.builtin === "map_values") {
            bstr = `m.values<${this.typeInfoManager.emitTypeAsStd(invk.resultType.tkeystr)}>()`;
        }
        else if(body.builtin === "map_entries") {
            bstr = `m.entries<${this.typeInfoManager.emitTypeAsStd(invk.resultType.tkeystr)}>()`;
        }
        else if(body.builtin === "map_union") {
            bstr = `${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapunion(m1, m2)`;
        }
        else if(body.builtin === "map_update") {
            bstr = `${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapupdate(m1, m2)`;
        }
        else if(body.builtin === "map_merge") {
            bstr = `${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapmerge(m1, m2)`;
        }
        else if(body.builtin === "map_meld") {
            const [opfn, opisSimple, opparams, opargs] = this.getParamInforForLambda(invk, "op");
            bstr = `${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapmeld<${opisSimple}>(m1, m2, [&ᐸclosureᐳ = op](${opparams}){ return ${opfn}(ᐸclosureᐳ, ${opargs}); })`;
        }
        else if(body.builtin === "map_keyintersection") {
            bstr = `${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapkeyintersection<${this.typeInfoManager.emitTypeAsStd(invk.params[1].type.tkeystr)}>(m, ks)`;
        }
        else if(body.builtin === "map_keydifference") {
            bstr = `${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapkeydifference<>(m, ks)`;
        }
        else if(body.builtin === "map_unionref") {
            bstr = `m1 = ${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapunion(m1, m2)`;
        }
        else if(body.builtin === "map_updateref") {
            bstr = `m1 = ${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapupdate(m1, m2)`;
        }
        else if(body.builtin === "map_mergeref") {
            bstr = `m1 = ${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapmerge(m1, m2)`;
        }
        else if(body.builtin === "map_meldref") {
            const [opfn, opisSimple, opparams, opargs] = this.getParamInforForLambda(invk, "op");
            bstr = `m1 = ${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapmeld<${opisSimple}>(m1, m2, [&ᐸclosureᐳ = op](${opparams}){ return ${opfn}(ᐸclosureᐳ, ${opargs}); })`;
        }
        else if(body.builtin === "map_keyintersectionref") {
            bstr = `m = ${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapkeyintersection<${this.typeInfoManager.emitTypeAsStd(invk.params[1].type.tkeystr)}>(m, ks)`;
        }
        else if(body.builtin === "map_keydifferenceref") {
            bstr = `m = ${this.typeInfoManager.emitTypeAsStd(invk.params[0].type.tkeystr)}::mapkeydifference<${this.typeInfoManager.emitTypeAsStd(invk.params[1].type.tkeystr)}>(m, ks)`;
        }
        else {
            assert(false, "CPPEmitter: need to implement builtin body emission " + body.builtin);
        }

        if(invk.resultType instanceof IRVoidTypeSignature) {
            return `{ ${bstr}; }`;
        }
        else {
            return `{ ${prestr == "" ? "" : prestr + " "}return ${bstr}; }`;
        }
    }

    private emitHoleBody(invk: IRInvokeDecl, body: IRHoleBody, indent: string | undefined): string {
        const ffinfo = this.irasm.code.find((c) => c.srcpath === invk.file) as IRCodeFileInfo;

        const holeid = this.holeidctr++;
        const linestart = body.startline;
        const lineend = body.endline;
        const doccomment = invk.docstr !== undefined ? `std::make_optional(std::string("${invk.docstr.text}"))` : `std::nullopt`;

        const argtypes = invk.params.map((p) => `&ᐸRuntimeᐳ::g_typeinfo_${TransformCPPNameManager.convertTypeKey(p.type.tkeystr)}`);
        const resulttype = `&ᐸRuntimeᐳ::g_typeinfo_${TransformCPPNameManager.convertTypeKey(invk.resultType.tkeystr)}`;

        const ctxdecl = `${RUNTIME_NAMESPACE}::HoleBodyContext(${holeid}, std::string("${invk.ikey}"), std::string("${ffinfo.filename}"), ${linestart}, ${lineend}, ${doccomment}, {${argtypes.join(", ")}}, ${resulttype})`;

        const args = invk.params.map((p) => `&${p.name}`);

        return '{\n' +
        `    ${RUNTIME_NAMESPACE}::HoleBodyContext* ctx = ${RUNTIME_NAMESPACE}::g_hole_body_contexts.getHoleContextForID(${holeid});\n` +
        `    if(ctx == nullptr) {\n` +
        `        ${RUNTIME_NAMESPACE}::g_hole_body_contexts.addHoleContextForID(${holeid}, ${ctxdecl});\n` +
        `        ctx = ${RUNTIME_NAMESPACE}::g_hole_body_contexts.getHoleContextForID(${holeid});\n` +
        `    }\n` +
        '\n' +
        `    const char* hhandle = std::getenv("HOLE_PROC");\n` +
        `    if(hhandle == nullptr) {\n` +
        `        ${RUNTIME_NAMESPACE}::bsq_abort("", 0, nullptr, "Holes handler (HOLE_PROC) set to abort (other options are 'user', 'llm-values', 'llm-gen', and 'llm-full')");\n` +
        `    }\n` +
        `    else if(std::strcmp(hhandle, "user") == 0) {\n` +
        `        std::vector<const void*> args = {${args.join(", ")}};\n` +
        `        ${this.typeInfoManager.emitTypeAsStd(invk.resultType.tkeystr)} result;\n` +
        `        ${RUNTIME_NAMESPACE}::g_hole_body_contexts.completeViaCommandLinePrompt(ctx, args, &result);\n` +
        `        return result;\n` +
        `    }\n` +
        `    else if(std::strcmp(hhandle, "llm-values") == 0) {\n` +
        `        std::vector<const void*> args = {${args.join(", ")}};\n` +
        `        ${this.typeInfoManager.emitTypeAsStd(invk.resultType.tkeystr)} result;\n` +
        `        ${RUNTIME_NAMESPACE}::g_hole_body_contexts.completeViaLLMValueGeneration(ctx, args, &result);\n` +
        `        return result;\n` +
        `    }\n` +
        `    else if(std::strcmp(hhandle, "llm-gen") == 0) {\n` +
        `        std::vector<const void*> args = {${args.join(", ")}};\n` +
        `        ${this.typeInfoManager.emitTypeAsStd(invk.resultType.tkeystr)} result;\n` +
        `        auto body = ${RUNTIME_NAMESPACE}::g_hole_body_contexts.completeViaLLMVCodeGeneration(ctx, args, &result);\n` +
        `        std::cout << "Generated body: " << body << std::endl;\n` +
        `        return result;\n` +
        `    }\n` +
        `    else {\n` +
        `        ${RUNTIME_NAMESPACE}::bsq_abort("", 0, nullptr, "Holes handler (HOLE_PROC) was not recognized. Valid options are 'user', 'llm-values', 'llm-gen', and 'llm-full')");\n` +
        `    }\n` +
        `}`
        ;
    }

    private emitBody(invk: IRInvokeDecl, indent: string | undefined): string {
        const body = invk.body;

        if(body instanceof IRBuiltinBody) {
            return this.emitBuiltinBody(invk, body, indent);
        }
        else if(body instanceof IRHoleBody) {
            return this.emitHoleBody(invk, body, indent);
        }
        else {
            const sbody = body as IRStandardBody;

            return this.emitStatementList(sbody.statements, undefined, undefined, indent);
        }
    }

    private emitPreconditionCheckFunction(ipcs: IRPreConditionDecl, invk: IRInvokeMetaDecl): [string, string] {
        const fname = TransformCPPNameManager.generateNameForInvokePreconditionCheck(invk.ikey, ipcs.requiresidx);
        const params = invk.params.map((p) => `${this.typeInfoManager.emitTypeAsParameter(p.type.tkeystr, false, p.type instanceof IRLambdaParameterPackTypeSignature)} ${TransformCPPNameManager.convertIdentifier(p.name)}`);

        const bodystr = this.emitStatementList(ipcs.stmts, undefined, undefined, "");

        const ideclstr = `Bool ${fname}(${params.join(", ")});`;
        const idefstr = `Bool ${fname}(${params.join(", ")}) ${bodystr}`;

        return [ideclstr, idefstr];
    }

    private emitPostconditionCheckFunction(ipcs: IRPostConditionDecl, invk: IRInvokeMetaDecl, haspassing: boolean): [string, string] {
        const fname = TransformCPPNameManager.generateNameForInvokePostconditionCheck(invk.ikey, ipcs.ensuresidx);
        const sparams = invk.params.map((p) => `${this.typeInfoManager.emitTypeAsParameter(p.type.tkeystr, false, p.type instanceof IRLambdaParameterPackTypeSignature)} ${TransformCPPNameManager.convertIdentifier(p.name)}`);
        
        const rparam = `${this.typeInfoManager.emitTypeAsParameter(invk.resultType.tkeystr, false, false)} ${TransformCPPNameManager.convertIdentifier("$return")}`;

        let params: string[];
        if(!haspassing) {
            params = [rparam, ...sparams];
        }
        else {
            const pparam = invk.params.find((p) => p.pkind !== undefined) as IRInvokeParameterDecl;
            const iparam = `${this.typeInfoManager.emitTypeAsParameter(pparam.type.tkeystr, false, pparam.type instanceof IRLambdaParameterPackTypeSignature)} ${TransformCPPNameManager.convertIdentifier("$" + pparam.name)}`;

            params = [rparam, ...sparams];
            if(pparam.pkind !== "out" && pparam.pkind !== "out?") {
                params = [rparam, iparam, ...sparams];
            }
        }

        const bodystr = this.emitStatementList(ipcs.stmts, undefined, undefined, "");

        const ideclstr = `Bool ${fname}(${params.join(", ")});`;
        const idefstr = `Bool ${fname}(${params.join(", ")}) ${bodystr}`;

        return [ideclstr, idefstr];
    }

    private emitInvariantFunction(iinv: IRInvariantDecl, tdecl: IRAbstractNominalTypeDecl, pinfo: {pname: string, ptype: IRTypeSignature}[]): [string, string] {
        const fname = TransformCPPNameManager.generateNameForInvariantFunction(tdecl.tkey, iinv.invariantidx);
        const params = pinfo.map((p) => `${this.typeInfoManager.emitTypeAsParameter(p.ptype.tkeystr, false, p.ptype instanceof IRLambdaParameterPackTypeSignature)} ${TransformCPPNameManager.convertIdentifier(p.pname)}`);

        const bodystr = this.emitStatementList(iinv.stmts, undefined, undefined, "");

        const ideclstr = `Bool ${fname}(${params.join(", ")});`;
        const idefstr = `Bool ${fname}(${params.join(", ")}) ${bodystr}`;

        return [ideclstr, idefstr];
    }

    private emitValidateFunction(ival: IRValidateDecl, tdecl: IRAbstractNominalTypeDecl, pinfo: {pname: string, ptype: IRTypeSignature}[]): [string, string] {
        const fname = TransformCPPNameManager.generateNameForValidateFunction(tdecl.tkey, ival.validateidx);
        const params = pinfo.map((p) => `${this.typeInfoManager.emitTypeAsParameter(p.ptype.tkeystr, false, p.ptype instanceof IRLambdaParameterPackTypeSignature)} ${TransformCPPNameManager.convertIdentifier(p.pname)}`);

        const bodystr = this.emitStatementList(ival.stmts, undefined, undefined, "");

        const ideclstr = `Bool ${fname}(${params.join(", ")});`;
        const idefstr = `Bool ${fname}(${params.join(", ")}) ${bodystr}`;

        return [ideclstr, idefstr];
    }
   
    emitConstantDeclInfo(iconst: IRConstantDecl): [string, string] {
        const gvname = `BSQ_g_${TransformCPPNameManager.generateNameForConstantKey(iconst.ckey)}`;
        const staticsstr = `std::optional<${this.typeInfoManager.emitTypeAsStd(iconst.declaredType.tkeystr)}*> ${gvname} = std::nullopt;`;
        
        const bytes = this.typeInfoManager.getLayoutInfo(iconst.declaredType.tkeystr).bytesize;
        const bodystr = this.emitStatementList(iconst.stmts, 
            [`if(${gvname}.has_value()) { return *(${gvname}.value()); }`],
            [
                `${this.typeInfoManager.emitTypeAsStd(iconst.declaredType.tkeystr)}* dptr = (${this.typeInfoManager.emitTypeAsStd(iconst.declaredType.tkeystr)}*) ᐸRuntimeᐳ::g_alloc_info.getGlobalRegionStorageOfSize(${bytes});`,
                `*dptr = ${this.emitIRSimpleExpression(iconst.value, true)};`, 
                `${gvname} = std::make_optional(dptr); return *(${gvname}.value());`
            ], 
            undefined
        );
        
        const cdeclstr = `${this.typeInfoManager.emitTypeAsStd(iconst.declaredType.tkeystr)} ${TransformCPPNameManager.generateNameForConstantKey(iconst.ckey)}();`;
        const cdefstr = `${staticsstr}\n${this.typeInfoManager.emitTypeAsStd(iconst.declaredType.tkeystr)} ${TransformCPPNameManager.generateNameForConstantKey(iconst.ckey)}() { ${bodystr} }`;

        return [cdeclstr, cdefstr];
    }

    private emitIRInvokeParameterDecl(iparam: IRInvokeParameterDecl): string {
        assert(iparam.defaultValue === undefined, "CPPEmitter: need to implement default value handling in invoke parameter decl emission");

        const ptypstr = this.typeInfoManager.emitTypeAsParameter(iparam.type.tkeystr, iparam.pkind !== undefined, iparam.type instanceof IRLambdaParameterPackTypeSignature);
        if(iparam.skind === undefined) {
            return `${ptypstr} ${TransformCPPNameManager.convertIdentifier(iparam.name)}`;
        }
        else {
            if(iparam.skind === "this" || iparam.skind === "self") {
                return `${ptypstr} ${TransformCPPNameManager.convertIdentifier(iparam.name)}`;
            }
            else if(iparam.skind === "lcapture") {
                return `${ptypstr} ${CLOSURE_CAPTURE_NAME}`;
            }
            else {
                assert(false, "CPPEmitter: need to implement support for non-lcapture special parameter kinds in invoke parameter decl emission");
            }
        }
    }

    private emitIRInvokeDeclInfo(invk: IRInvokeDecl): [string, string] {
        const haspassing = invk.params.some((p) => p.pkind !== undefined);

        const precondinfo = invk.preconditions.map((ipcs) => this.emitPreconditionCheckFunction(ipcs, invk));
        const postcondinfo = invk.postconditions.map((ipcs) => this.emitPostconditionCheckFunction(ipcs, invk, haspassing));

        const ppdecls = [...precondinfo, ...postcondinfo].map((ppc) => ppc[0]);
        const ppdefs = [...precondinfo, ...postcondinfo].map((ppc) => ppc[1]);

        const paramstrs = invk.params.map((param) => this.emitIRInvokeParameterDecl(param)).join(", ");
        const rettyps = this.typeInfoManager.emitTypeAsReturn(invk.resultType.tkeystr);

        const bodystr = this.emitBody(invk, "");
        
        const ideclstr = `${rettyps} ${TransformCPPNameManager.convertInvokeKey(invk.ikey)}(${paramstrs});`;
        const idefstr = `${rettyps} ${TransformCPPNameManager.convertInvokeKey(invk.ikey)}(${paramstrs}) ${bodystr}`;

        return [(ppdecls.length !== 0 ? ppdecls.join("\n") + "\n" : "") + ideclstr, (ppdefs.length !== 0 ? ppdefs.join("\n") + "\n" : "") + idefstr];
    }

    private emitIRTaskActionDeclInfo(itaskaction: IRTaskActionDecl): [string, string] {
        const haspassing = itaskaction.params.some((p) => p.pkind !== undefined);

        const precondinfo = itaskaction.preconditions.map((ipcs) => this.emitPreconditionCheckFunction(ipcs, itaskaction));
        const postcondinfo = itaskaction.postconditions.map((ipcs) => this.emitPostconditionCheckFunction(ipcs, itaskaction, haspassing));

        const ppdecls = [...precondinfo, ...postcondinfo].map((ppc) => ppc[0]);
        const ppdefs = [...precondinfo, ...postcondinfo].map((ppc) => ppc[1]);

        const paramstrs = itaskaction.params.map((param) => this.emitIRInvokeParameterDecl(param)).join(", ");
        const rettyps = this.typeInfoManager.emitTypeAsReturn(itaskaction.resultType.tkeystr);

        const bodystr = this.emitBody(itaskaction, "");
        
        const ideclstr = `${rettyps} ${TransformCPPNameManager.convertInvokeKey(itaskaction.ikey)}(${paramstrs});`;
        const idefstr = `${rettyps} ${TransformCPPNameManager.convertInvokeKey(itaskaction.ikey)}(${paramstrs}) ${bodystr}`;

        return [(ppdecls.length !== 0 ? ppdecls.join("\n") + "\n" : "") + ideclstr, (ppdefs.length !== 0 ? ppdefs.join("\n") + "\n" : "") + idefstr];
    }

    private emitEnumTypeInfoDecl(tdecl: IREnumTypeDecl): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey); 

        return `namespace ᐸRuntimeᐳ { inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
        `        ${ttid.bsqtypeid},\n` +
        `        8,\n` +
        `        1,\n` +
        `        LayoutTag::Value,\n` +
        `        nullptr,\n` +
        `        nullptr,\n` +
        `        0,\n` +
        `        nullptr,\n` +
        `        0,\n` +
        `        TypeOpDispatchInfo{ (ValidatingConstructorFp)validatingConstructor_${ctname}, (JSONParseToBSQFp)&jsonParseToBSQ_Enum, (ParseToBSQFp)&parseToBSQ_Enum, (BSQToJSONFp)&bsqToJSON_Enum, (BSQToBAPIFp)&bsqToBAPI_Enum, (DisplayValueFp)&displayValue_Enum },\n` +
        `        "${tdecl.tkey}",\n` +
        `        true\n` +
        `    };\n` +
        `}`;
    }

    private emitSomeTypeInfoDecl(tdecl: IRSomeTypeDecl): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const oftt = this.typeInfoManager.emitTypeAsStd(tdecl.ttype.tkeystr);
        const fttid = this.typeInfoManager.getTypeInfo(tdecl.ttype.tkeystr);

        const superlist = (this.irasm.concretesupertypes.get(tdecl.tkey) as IRTypeSignature[]).map((tt) => this.typeInfoManager.getTypeInfo(tt.tkeystr).bsqtypeid).sort();
        let superdecl = "";
        let supertable = "nullptr";
        if(superlist.length !== 0) {
            superdecl = `    inline constexpr uint32_t g_supertypes_${ctname}[${superlist.length}] = { ${superlist.join(", ")} };\n`;
            supertable = `g_supertypes_${ctname}`;
        }
        
        const ftdecl = `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[1] = { { -1, ${fttid.bsqtypeid}, 0, 0, nullptr, "value", "value" } };\n`;

        return `namespace ᐸRuntimeᐳ {\n` +
            superdecl +
            ftdecl +
            `    inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
            `        ${ttid.bsqtypeid},\n` +
            `        ${ttid.bytesize},\n` +
            `        ${ttid.slotcount},\n` +
            `        LayoutTag::${ttid.tag},\n` +
            `        ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"},\n` +
            `        ${supertable},\n` +
            `        ${superlist.length},\n` +
            `        g_ftable_${ctname},\n` +
            `        1,\n` +
            `        TypeOpDispatchInfo{ (ValidatingConstructorFp)nullptr, (JSONParseToBSQFp)&jsonParseToBSQ_Some<${oftt}>, (ParseToBSQFp)&parseToBSQ_Some<${oftt}>, (BSQToJSONFp)&bsqToJSON_Some<${oftt}>, (BSQToBAPIFp)&bsqToBAPI_Some<${oftt}>, (DisplayValueFp)&displayValue_Some<${oftt}> },\n` +
            `        "${tdecl.tkey}",\n` +
            `        ${ttid.quickrelease}\n` +
            `    };\n` +
            `}`;
    }

    private emitAPIResultEntityTypeInfoDecl(tdecl: IRAPIResultEntityTypeDecl, kind: string): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const oftt = this.typeInfoManager.emitTypeAsStd(tdecl.ttype.tkeystr);
        const fttid = this.typeInfoManager.getTypeInfo(tdecl.ttype.tkeystr);

        const superlist = (this.irasm.concretesupertypes.get(tdecl.tkey) as IRTypeSignature[]).map((tt) => this.typeInfoManager.getTypeInfo(tt.tkeystr).bsqtypeid).sort();
        let superdecl = "";
        let supertable = "nullptr";
        if(superlist.length !== 0) {
            superdecl = `    inline constexpr uint32_t g_supertypes_${ctname}[${superlist.length}] = { ${superlist.join(", ")} };\n`;
            supertable = `g_supertypes_${ctname}`;
        }

        const ftdecl = `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[1] = { { -1, ${fttid.bsqtypeid}, 32, 4, nullptr, "value", "value" } };\n`;

        return `namespace ᐸRuntimeᐳ {\n` +
            superdecl +
            ftdecl +
            `    inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
            `        ${ttid.bsqtypeid},\n` +
            `        ${ttid.bytesize},\n` +
            `        ${ttid.slotcount},\n` +
            `        LayoutTag::${ttid.tag},\n` +
            `        ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"},\n` +
            `        ${supertable},\n` +
            `        ${superlist.length},\n` +
            `        g_ftable_${ctname},\n` +
            `        1,\n` +
            `        TypeOpDispatchInfo{ (ValidatingConstructorFp)nullptr, (JSONParseToBSQFp)&jsonParseToBSQ_APIResultEntity<${oftt}>, (ParseToBSQFp)&parseToBSQ_APIResultEntity<${oftt}>, (BSQToJSONFp)&bsqToJSON_APIResultEntity<${oftt}>, (BSQToBAPIFp)&bsqToBAPI_APIResultEntity<${oftt}>, (DisplayValueFp)&displayValue_APIResultEntity<${oftt}> },\n` +
            `        "${tdecl.tkey}",\n` +
            `        ${ttid.quickrelease}\n` +
            `    };\n` +
            `}`;
    }

    private emitTypeDeclTypeInfoDecl(tdecl: IRTypedeclAbstractTypeDecl): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const fttid = this.typeInfoManager.getTypeInfo(tdecl.valuetype.tkeystr);

        const superlist = (this.irasm.concretesupertypes.get(tdecl.tkey) as IRTypeSignature[]).map((tt) => this.typeInfoManager.getTypeInfo(tt.tkeystr).bsqtypeid).sort();
        let superdecl = "";
        let supertable = "nullptr";
        if(superlist.length !== 0) {
            superdecl = `    inline constexpr uint32_t g_supertypes_${ctname}[${superlist.length}] = { ${superlist.join(", ")} };\n`;
            supertable = `g_supertypes_${ctname}`;
        }
        
        const ftdecl = `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[1] = { { -1, ${fttid.bsqtypeid}, 0, 0, nullptr, "value", "value" } };\n`;

        return `namespace ᐸRuntimeᐳ {\n` +
            superdecl +
            ftdecl +
            `    inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
            `        ${ttid.bsqtypeid},\n` +
            `        ${ttid.bytesize},\n` +
            `        ${ttid.slotcount},\n` +
            `        LayoutTag::${ttid.tag},\n` +
            `        ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"},\n` +
            `        ${supertable},\n` +
            `        ${superlist.length},\n` +
            `        g_ftable_${ctname},\n` +
            `        1,\n` +
            `        TypeOpDispatchInfo{ (ValidatingConstructorFp)validatingConstructor_${ctname}, (JSONParseToBSQFp)&jsonParseToBSQ_Typedecl, (ParseToBSQFp)&parseToBSQ_Typedecl, (BSQToJSONFp)&bsqToJSON_Typedecl, (BSQToBAPIFp)&bsqToBAPI_Typedecl, (DisplayValueFp)&displayValue_Typedecl },\n` +
            `        "${tdecl.tkey}",\n` +
            `        ${ttid.quickrelease}\n` +
            `    };\n` +
            `}`;
    }

    private emitListTypeInfoDecl(tdecl: IRListTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const oftrepr = this.typeInfoManager.emitTypeAsStd(tdecl.oftype.tkeystr);
        const ofttid = this.typeInfoManager.getTypeInfo(tdecl.oftype.tkeystr);

        let eemask: string;
        if(ofttid.tag === LayoutTag.Ref) {
            eemask = "1";
        }
        else {
            if(ofttid.ptrmask !== undefined) {
                eemask = ofttid.ptrmask;
            }
            else {
                eemask = Array(ofttid.slotcount).fill("0").join("");
            }
        }
        
        const icapacity = LIST_T_INLINE_CAPACITY(ofttid.bytesize);
        const lcapacity = LIST_T_LEAF_CAPACITY(ofttid.bytesize);

        let inlinemask: string | undefined = undefined; 
        let leafmask: string | undefined = undefined;
        let nodemask: string | undefined = undefined;
        if(!/[1-5]/.test(eemask)) {
            nodemask = "0" + Array(lcapacity).fill(eemask).join("") + "110";
        }
        else {
            inlinemask = "0" + Array(icapacity).fill(eemask).join("");
            leafmask = "0" + Array(lcapacity).fill(eemask).join("");
            nodemask = "0" + Array(lcapacity).fill(eemask).join("") + "110";
        }
        
        const ftdecl = `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[1] = { { -1, ${ofttid.bsqtypeid}, 0, 0, nullptr, "value", "value" } };\n`;

        const posrb_treeleafid = ttid.bsqtypeid - 5;
        const posrb_treenodeid = ttid.bsqtypeid - 4;
        const posrb_treeid = ttid.bsqtypeid - 3;

        const listinlineid = ttid.bsqtypeid - 2;
        const listtreeid = ttid.bsqtypeid - 1;

        const tidecls = `namespace ᐸRuntimeᐳ {\n` +
        ftdecl +
        '\n' +
        `    inline constexpr TypeInfo g_typeinfo_PosRBTreeLeaf_${ctname} = g_typeinfo_PosRBTreeLeaf_generate<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY>(${posrb_treeleafid}, ${leafmask !== undefined ? `"${leafmask}"` : "nullptr"}, "PosRBTreeLeaf_${tdecl.tkey}", ${ofttid.quickrelease});\n` +
        `    inline constexpr TypeInfo g_typeinfo_PosRBTreeNode_${ctname} = g_typeinfo_PosRBTreeNode_generate<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY>(${posrb_treenodeid}, "${nodemask}", "PosRBTreeNode_${tdecl.tkey}");\n` +
        `    inline constexpr TypeInfo g_typeinfo_PosRBTree_${ctname} = g_typeinfo_PosRBTree_generate<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY, ${ttid.bsqtypeid}>(${posrb_treeid}, "PosRBTree_${tdecl.tkey}");\n` +
        '\n' +
        `    extern thread_local GCAllocator<PosRBTreeLeaf<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY>> PosRBTreeLeaf_${ctname}_allocator;\n` +
        `    extern thread_local GCAllocator<PosRBTreeNode<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY>> PosRBTreeNode_${ctname}_allocator;\n` +
        '\n' +
        `    inline constexpr TypeInfo g_typeinfo_${ctname}Inline = g_typeinfo_ListTInlineContent_generate<${oftrepr}>(${listinlineid}, ${inlinemask !== undefined ? `"${inlinemask}"` : "nullptr"}, "${tdecl.tkey}Inline");\n` +
        `    inline constexpr TypeInfo g_typeinfo_${ctname}Tree = g_typeinfo_ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>(${listtreeid}, "${tdecl.tkey}TreeContent");\n` +
        `    inline constexpr TypeInfo g_typeinfo_${ctname} = g_typeinfo_ListT_generate<${oftrepr}, ${ttid.bsqtypeid}>(${ttid.bsqtypeid}, g_ftable_${ctname}, ${inlinemask !== undefined ? `"${inlinemask}"` : "nullptr"}, "${tdecl.tkey}");\n` +
        `}`;

        const tidefs = `namespace ᐸRuntimeᐳ {\n` +
        `    thread_local GCAllocator<PosRBTreeLeaf<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY>> PosRBTreeLeaf_${ctname}_allocator(&g_typeinfo_PosRBTreeLeaf_${ctname});\n` +
        `    thread_local GCAllocator<PosRBTreeNode<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY>> PosRBTreeNode_${ctname}_allocator(&g_typeinfo_PosRBTreeNode_${ctname});\n` +
        '\n' +
        `    template<> const TypeInfo* PosRBTree<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY, ${ttid.bsqtypeid}>::s_leaftypeinfo = &g_typeinfo_PosRBTreeLeaf_${ctname};\n` +
        `    template<> thread_local GCAllocator<PosRBTreeLeaf<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY>>* PosRBTree<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY, ${ttid.bsqtypeid}>::s_leafallocator = &PosRBTreeLeaf_${ctname}_allocator;\n` +
        `    template<> const TypeInfo* PosRBTree<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY, ${ttid.bsqtypeid}>::s_nodetypeinfo = &g_typeinfo_PosRBTreeNode_${ctname};\n` +
        `    template<> thread_local GCAllocator<PosRBTreeNode<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY>>* PosRBTree<${oftrepr}, ListTTreeContent<${oftrepr}, ${ttid.bsqtypeid}>::MAX_LEAF_CAPACITY, ${ttid.bsqtypeid}>::s_nodeallocator = &PosRBTreeNode_${ctname}_allocator;\n` +
        `}`;

        return [tidecls, tidefs];
    }

    private emitMapEntryInfoDecl(tdecl: IRMapEntryTypeDecl): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const krepr = this.typeInfoManager.emitTypeAsStd(tdecl.ktype.tkeystr);
        const kttid = this.typeInfoManager.getTypeInfo(tdecl.ktype.tkeystr);

        const vrepr = this.typeInfoManager.emitTypeAsStd(tdecl.vtype.tkeystr);
        const vttid = this.typeInfoManager.getTypeInfo(tdecl.vtype.tkeystr);

        const ttdecl = `namespace ᐸRuntimeᐳ {\n` +
            `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[2] = { { -1, ${kttid.bsqtypeid}, 0, 0, nullptr, "key", "key" }, { -2, ${vttid.bsqtypeid}, ${kttid.bytesize}, ${kttid.slotcount}, nullptr, "value", "value" } };\n` +
            `    inline constexpr TypeInfo g_typeinfo_${ctname} = g_typeinfo_MapEntry_generate<${krepr}, ${vrepr}>(${ttid.bsqtypeid}, g_ftable_${ctname}, ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"}, "${tdecl.tkey}");\n` +
            `}`;

        return ttdecl;
    }

    private emitSetTypeInfoDecl(tdecl: IRSetTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const ofttid = this.typeInfoManager.getTypeInfo(tdecl.oftype.tkeystr);
        let eemask: string;
        if(ofttid.ptrmask !== undefined) {
            eemask = ofttid.ptrmask;
        }
        else {
            eemask = Array(ofttid.slotcount).fill("0").join("");
        }
        
        let leafmask: string | undefined = undefined;
        let nodemask: string | undefined = undefined;
        if(!/[1-5]/.test(eemask)) {
            nodemask = "0" + eemask + "110";
        }
        else {
            leafmask = "0" + eemask;
            nodemask = "0" + eemask + "110";
        }
        
        const cmprb_treeleafid = ttid.bsqtypeid - 3;
        const cmprb_treenodeid = ttid.bsqtypeid - 2;
        const cmprb_treeid = ttid.bsqtypeid - 1;

        const vrepr = this.typeInfoManager.emitTypeAsStd(tdecl.oftype.tkeystr);
        const vttid = this.typeInfoManager.getTypeInfo(tdecl.oftype.tkeystr);
        const erepr = `XSetEntry<${vrepr}>`;
        
        const tidecls = `namespace ᐸRuntimeᐳ {\n` +
        `    inline constexpr TypeInfo g_typeinfo_CmpRBTreeLeaf_${ctname} = g_typeinfo_CmpRBTreeLeaf_generate<${vrepr}, ${erepr}>(${cmprb_treeleafid}, ${leafmask !== undefined ? `"${leafmask}"` : "nullptr"}, "CmpRBTreeLeaf_${tdecl.tkey}", ${ofttid.quickrelease});\n` +
        `    inline constexpr TypeInfo g_typeinfo_CmpRBTreeNode_${ctname} = g_typeinfo_CmpRBTreeNode_generate<${vrepr}, ${erepr}>(${cmprb_treenodeid}, "${nodemask}", "CmpRBTreeNode_${tdecl.tkey}");\n` +
        `    inline constexpr TypeInfo g_typeinfo_CmpRBTree_${ctname} = g_typeinfo_CmpRBTree_generate<${vrepr}, ${erepr}, ${ttid.bsqtypeid}>(${cmprb_treeid}, "CmpRBTree_${tdecl.tkey}");\n` +
        '\n' +
        `    extern thread_local GCAllocator<CmpRBTreeLeaf<${vrepr}, ${erepr}>> CmpRBTreeLeaf_${ctname}_allocator;\n` +
        `    extern thread_local GCAllocator<CmpRBTreeNode<${vrepr}, ${erepr}>> CmpRBTreeNode_${ctname}_allocator;\n` +
        '\n' +
        `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[1] = { { -1, ${vttid.bsqtypeid}, 0, 0, nullptr, "value", "value" } };\n` +
        `    inline constexpr TypeInfo g_typeinfo_${ctname} = g_typeinfo_SetT_generate<${vrepr}, ${ttid.bsqtypeid}>(${ttid.bsqtypeid}, g_ftable_${ctname}, "1", "${tdecl.tkey}");\n` +
        `}`;

        const tidefs = `namespace ᐸRuntimeᐳ {\n` +
        `    thread_local GCAllocator<CmpRBTreeLeaf<${vrepr}, ${erepr}>> CmpRBTreeLeaf_${ctname}_allocator(&g_typeinfo_CmpRBTreeLeaf_${ctname});\n` +
        `    thread_local GCAllocator<CmpRBTreeNode<${vrepr}, ${erepr}>> CmpRBTreeNode_${ctname}_allocator(&g_typeinfo_CmpRBTreeNode_${ctname});\n` +
        '\n' +
        `    template<> const TypeInfo* CmpRBTree<${vrepr}, ${erepr}, ${ttid.bsqtypeid}>::s_leaftypeinfo = &g_typeinfo_CmpRBTreeLeaf_${ctname};\n` +
        `    template<> thread_local GCAllocator<CmpRBTreeLeaf<${vrepr}, ${erepr}>>* CmpRBTree<${vrepr}, ${erepr}, ${ttid.bsqtypeid}>::s_leafallocator = &CmpRBTreeLeaf_${ctname}_allocator;\n` +
        `    template<> const TypeInfo* CmpRBTree<${vrepr}, ${erepr}, ${ttid.bsqtypeid}>::s_nodetypeinfo = &g_typeinfo_CmpRBTreeNode_${ctname};\n` +
        `    template<> thread_local GCAllocator<CmpRBTreeNode<${vrepr}, ${erepr}>>* CmpRBTree<${vrepr}, ${erepr}, ${ttid.bsqtypeid}>::s_nodeallocator = &CmpRBTreeNode_${ctname}_allocator;\n` +
        `}`;

        return [tidecls, tidefs];
    }

    private emitMapTypeInfoDecl(tdecl: IRMapTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const ofttid = this.typeInfoManager.getTypeInfo(tdecl.oftype.tkeystr);
        let eemask: string;
        if(ofttid.ptrmask !== undefined) {
            eemask = ofttid.ptrmask;
        }
        else {
            eemask = Array(ofttid.slotcount).fill("0").join("");
        }
        
        let leafmask: string | undefined = undefined;
        let nodemask: string | undefined = undefined;
        if(!/[1-5]/.test(eemask)) {
            nodemask = "0" + eemask + "110";
        }
        else {
            leafmask = "0" + eemask;
            nodemask = "0" + eemask + "110";
        }
        
        const cmprb_treeleafid = ttid.bsqtypeid - 3;
        const cmprb_treenodeid = ttid.bsqtypeid - 2;
        const cmprb_treeid = ttid.bsqtypeid - 1;

        const krepr = this.typeInfoManager.emitTypeAsStd(tdecl.ktype.tkeystr);
        const kttid = this.typeInfoManager.getTypeInfo(tdecl.ktype.tkeystr);

        const vrepr = this.typeInfoManager.emitTypeAsStd(tdecl.vtype.tkeystr);
        const vttid = this.typeInfoManager.getTypeInfo(tdecl.vtype.tkeystr);
        const erepr = `XMapEntry<${krepr}, ${vrepr}>`;

        const tidecls = `namespace ᐸRuntimeᐳ {\n` +
        `    inline constexpr TypeInfo g_typeinfo_CmpRBTreeLeaf_${ctname} = g_typeinfo_CmpRBTreeLeaf_generate<${krepr}, ${erepr}>(${cmprb_treeleafid}, ${leafmask !== undefined ? `"${leafmask}"` : "nullptr"}, "CmpRBTreeLeaf_${tdecl.tkey}", ${ofttid.quickrelease});\n` +
        `    inline constexpr TypeInfo g_typeinfo_CmpRBTreeNode_${ctname} = g_typeinfo_CmpRBTreeNode_generate<${krepr}, ${erepr}>(${cmprb_treenodeid}, "${nodemask}", "CmpRBTreeNode_${tdecl.tkey}");\n` +
        `    inline constexpr TypeInfo g_typeinfo_CmpRBTree_${ctname} = g_typeinfo_CmpRBTree_generate<${krepr}, ${erepr}, ${ttid.bsqtypeid}>(${cmprb_treeid}, "CmpRBTree_${tdecl.tkey}");\n` +
        '\n' +
        `    extern thread_local GCAllocator<CmpRBTreeLeaf<${krepr}, ${erepr}>> CmpRBTreeLeaf_${ctname}_allocator;\n` +
        `    extern thread_local GCAllocator<CmpRBTreeNode<${krepr}, ${erepr}>> CmpRBTreeNode_${ctname}_allocator;\n` +
        '\n' +
        `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[2] = { { -1, ${kttid.bsqtypeid}, 0, 0, nullptr, "key", "key" }, { -2, ${vttid.bsqtypeid}, ${kttid.bytesize}, ${kttid.slotcount}, nullptr, "value", "value" } };\n` +
        `    inline constexpr TypeInfo g_typeinfo_${ctname} = g_typeinfo_MapKV_generate<${krepr}, ${vrepr}, ${ttid.bsqtypeid}>(${ttid.bsqtypeid}, g_ftable_${ctname}, "1", "${tdecl.tkey}");\n` +
        `}`;

        const tidefs = `namespace ᐸRuntimeᐳ {\n` +
        `    thread_local GCAllocator<CmpRBTreeLeaf<${krepr}, ${erepr}>> CmpRBTreeLeaf_${ctname}_allocator(&g_typeinfo_CmpRBTreeLeaf_${ctname});\n` +
        `    thread_local GCAllocator<CmpRBTreeNode<${krepr}, ${erepr}>> CmpRBTreeNode_${ctname}_allocator(&g_typeinfo_CmpRBTreeNode_${ctname});\n` +
        '\n' +
        `    template<> const TypeInfo* CmpRBTree<${krepr}, ${erepr}, ${ttid.bsqtypeid}>::s_leaftypeinfo = &g_typeinfo_CmpRBTreeLeaf_${ctname};\n` +
        `    template<> thread_local GCAllocator<CmpRBTreeLeaf<${krepr}, ${erepr}>>* CmpRBTree<${krepr}, ${erepr}, ${ttid.bsqtypeid}>::s_leafallocator = &CmpRBTreeLeaf_${ctname}_allocator;\n` +
        `    template<> const TypeInfo* CmpRBTree<${krepr}, ${erepr}, ${ttid.bsqtypeid}>::s_nodetypeinfo = &g_typeinfo_CmpRBTreeNode_${ctname};\n` +
        `    template<> thread_local GCAllocator<CmpRBTreeNode<${krepr}, ${erepr}>>* CmpRBTree<${krepr}, ${erepr}, ${ttid.bsqtypeid}>::s_nodeallocator = &CmpRBTreeNode_${ctname}_allocator;\n` +
        `}`;

        return [tidecls, tidefs];
    }

    private loadFieldDeclFromInfo(tdecl: IRAbstractEntityTypeDecl, finfo: FieldOffsetInfo): [IRAbstractNominalTypeDecl, IRMemberFieldDecl] {
        const cftypekey = (tdecl.saturatedBFieldInfo.map((bf) => [bf.fkey, bf.containingtype]).find((fp) => fp[0] === finfo.fkey) as [string, IRNominalTypeSignature])[1].tkeystr;    
        const cftype = this.irasm.alltypes.get(cftypekey) as IRAbstractNominalTypeDecl;
        const ff = cftype.fields.find((f) => f.fkey === finfo.fkey) as IRMemberFieldDecl;

        return [cftype, ff];
    }

    private emitEntityTypeInfoWForwarDecl(tdecl: IRAbstractEntityTypeDecl): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const superlist = (this.irasm.concretesupertypes.get(tdecl.tkey) as IRTypeSignature[]).map((tt) => this.typeInfoManager.getTypeInfo(tt.tkeystr).bsqtypeid).sort();
        let superdecl = "";
        let supertable = "nullptr";
        if(superlist.length !== 0) {
            superdecl = `    inline constexpr uint32_t g_supertypes_${ctname}[${superlist.length}] = { ${superlist.join(", ")} };\n`;
            supertable = `g_supertypes_${ctname}`;
        }

        let ftdecl = "";
        let ftable = "nullptr";
        if(ttid.ftable.length !== 0) {
            ftdecl = `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[${ttid.ftable.length}] = {\n` +
            ttid.ftable.map((fte) => {
                const fttid = this.typeInfoManager.getTypeInfo(fte.ftype.tkeystr);
                const [ftdecl, fdecl] = this.loadFieldDeclFromInfo(tdecl, fte);
                const dfparsekey = fdecl.defaultValue !== undefined ? TransformCPPNameManager.generateNameForFieldDefaultFunction(ftdecl.tkey, fdecl.fname, true) : "nullptr";

                return `        { ${fte.fid}, ${fttid.bsqtypeid}, ${fte.offset * 8}, ${fte.offset}, ${dfparsekey}, "${fte.fkey}", "${fte.fname}" }`;
            }).join(",\n") + "\n" +
            `    };\n`;
            ftable = `g_ftable_${ctname}`;
        }

        const vconsdecl = `    void validatingConstructor_${ctname}(void** argptrs, void* resptr);\n`;

        return  superdecl +
                ftdecl +
                vconsdecl +
                `    inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
                `        ${ttid.bsqtypeid},\n` +
                `        ${ttid.bytesize},\n` +
                `        ${ttid.slotcount},\n` +
                `        LayoutTag::${ttid.tag},\n` +
                `        ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"},\n` +
                `        ${supertable},\n` +
                `        ${superlist.length},\n` +
                `        ${ftable},\n` +
                `        ${ttid.ftable.length},\n` +
                `        TypeOpDispatchInfo{ (ValidatingConstructorFp)validatingConstructor_${ctname}, (JSONParseToBSQFp)&jsonParseToBSQ_Entity, (ParseToBSQFp)&parseToBSQ_Entity, (BSQToJSONFp)&bsqToJSON_Entity, (BSQToBAPIFp)&bsqToBAPI_Entity, (DisplayValueFp)&displayValue_Entity },\n` +
                `        "${tdecl.tkey}",\n` +
                `        ${ttid.quickrelease}\n` +
                `    };`;
    }

    private emitEntityTypeInfoDecl(tdecl: IRAbstractEntityTypeDecl): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const superlist = (this.irasm.concretesupertypes.get(tdecl.tkey) as IRTypeSignature[]).map((tt) => this.typeInfoManager.getTypeInfo(tt.tkeystr).bsqtypeid).sort();
        let superdecl = "";
        let supertable = "nullptr";
        if(superlist.length !== 0) {
            superdecl = `    inline constexpr uint32_t g_supertypes_${ctname}[${superlist.length}] = { ${superlist.join(", ")} };\n`;
            supertable = `g_supertypes_${ctname}`;
        }
        
        let ftdecl = "";
        let ftable = "nullptr";
        if(ttid.ftable.length !== 0) {
            ftdecl = `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[${ttid.ftable.length}] = {\n` +
            ttid.ftable.map((fte) => {
                const fttid = this.typeInfoManager.getTypeInfo(fte.ftype.tkeystr);
                const [ftdecl, fdecl] = this.loadFieldDeclFromInfo(tdecl, fte);
                const dfparsekey = fdecl.defaultValue !== undefined ? TransformCPPNameManager.generateNameForFieldDefaultFunction(ftdecl.tkey, fdecl.fname, true) : "nullptr";

                return `        { ${fte.fid}, ${fttid.bsqtypeid}, ${fte.offset * 8}, ${fte.offset}, ${dfparsekey}, "${fte.fkey}", "${fte.fname}" }`;
            }).join(",\n") + "\n" +
            `    };\n`;
            ftable = `g_ftable_${ctname}`;
        }

        const vconsdecl = `    void validatingConstructor_${ctname}(void** argptrs, void* resptr);\n`;

        return `namespace ᐸRuntimeᐳ {\n` +
            superdecl +
            ftdecl +
            vconsdecl +
            `    inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
            `        ${ttid.bsqtypeid},\n` +
            `        ${ttid.bytesize},\n` +
            `        ${ttid.slotcount},\n` +
            `        LayoutTag::${ttid.tag},\n` +
            `        ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"},\n` +
            `        ${supertable},\n` +
            `        ${superlist.length},\n` +
            `        ${ftable},\n` +
            `        ${ttid.ftable.length},\n` +
            `        TypeOpDispatchInfo{ (ValidatingConstructorFp)validatingConstructor_${ctname}, (JSONParseToBSQFp)&jsonParseToBSQ_Entity, (ParseToBSQFp)&parseToBSQ_Entity, (BSQToJSONFp)&bsqToJSON_Entity, (BSQToBAPIFp)&bsqToBAPI_Entity, (DisplayValueFp)&displayValue_Entity },\n` +
            `        "${tdecl.tkey}",\n` +
            `        ${ttid.quickrelease}\n` +
            `    };\n` +
            `}`;
    }

    private emitEntityTypeInfoWAllocInfo(tdecl: IRAbstractEntityTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey); 

        const superlist = (this.irasm.concretesupertypes.get(tdecl.tkey) as IRTypeSignature[]).map((tt) => this.typeInfoManager.getTypeInfo(tt.tkeystr).bsqtypeid).sort();
        let superdecl = "";
        let supertable = "nullptr";
        if(superlist.length !== 0) {
            superdecl = `    inline constexpr uint32_t g_supertypes_${ctname}[${superlist.length}] = { ${superlist.join(", ")} };\n`;
            supertable = `g_supertypes_${ctname}`;
        }

        let ftdecl = "";
        let ftable = "nullptr";
        if(ttid.ftable.length !== 0) {
            ftdecl = `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[${ttid.ftable.length}] = {\n` +
            ttid.ftable.map((fte) => {
                const fttid = this.typeInfoManager.getTypeInfo(fte.ftype.tkeystr);
                const [ftdecl, fdecl] = this.loadFieldDeclFromInfo(tdecl, fte);
                const dfparsekey = fdecl.defaultValue !== undefined ? TransformCPPNameManager.generateNameForFieldDefaultFunction(ftdecl.tkey, fdecl.fname, true) : "nullptr";

                return `        { ${fte.fid}, ${fttid.bsqtypeid}, ${fte.offset * 8}, ${fte.offset}, ${dfparsekey}, "${fte.fkey}", "${fte.fname}" }`;
            }).join(",\n") + "\n" +
            `    };\n`;
            ftable = `g_ftable_${ctname}`;
        }

        const vconsdecl = `    void validatingConstructor_${ctname}(void** argptrs, void* resptr);\n`;

        //we emit these typeinfos with the forward decls
        if(this.irasm.typedepcycles.some((cyc) => cyc.find((tt) => tt.tkeystr === tdecl.tkey))) {
            return [`namespace ᐸRuntimeᐳ {\n` +
                `    extern thread_local GCAllocator<${ctname}> ${ctname}_allocator;\n` +
                `}`,
                `namespace ᐸRuntimeᐳ { thread_local GCAllocator<${ctname}> ${ctname}_allocator(&g_typeinfo_${ctname}); }`
            ];
        }
        else {
            return [`namespace ᐸRuntimeᐳ {\n` +
                superdecl +
                ftdecl +
                vconsdecl +
                `    inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
                `        ${ttid.bsqtypeid},\n` +
                `        ${ttid.bytesize},\n` +
                `        ${ttid.slotcount},\n` +
                `        LayoutTag::${ttid.tag},\n` +
                `        ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"},\n` +
                `        ${supertable},\n` +
                `        ${superlist.length},\n` +
                `        ${ftable},\n` +
                `        ${ttid.ftable.length},\n` +
                `        TypeOpDispatchInfo{ (ValidatingConstructorFp)validatingConstructor_${ctname}, (JSONParseToBSQFp)&jsonParseToBSQ_Entity, (ParseToBSQFp)&parseToBSQ_Entity, (BSQToJSONFp)&bsqToJSON_Entity, (BSQToBAPIFp)&bsqToBAPI_Entity, (DisplayValueFp)&displayValue_Entity },\n` +
                `        "${tdecl.tkey}",\n` +
                `        ${ttid.quickrelease}\n` +
                `    };\n` +
                `    extern thread_local GCAllocator<${ctname}> ${ctname}_allocator;\n` +
                `}`,
                `namespace ᐸRuntimeᐳ { thread_local GCAllocator<${ctname}> ${ctname}_allocator(&g_typeinfo_${ctname}); }`
            ];
        }
    }

    private emitOptionTypeInfoDecl(tdecl: IROptionTypeDecl): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const oftt = this.typeInfoManager.emitTypeAsStd(tdecl.ttype.tkeystr);
        const fttid = this.typeInfoManager.getTypeInfo(tdecl.ttype.tkeystr);
        const somettid = this.typeInfoManager.getTypeInfo(tdecl.sometype.tkeystr);

        const ftdecl = `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[2] = { { -1, ${fttid.bsqtypeid}, 0, 0, nullptr, "value", "value" }, { -2, ${somettid.bsqtypeid}, 0, 0, nullptr, "somevalue", "somevalue" } };\n`;
        
        return `namespace ᐸRuntimeᐳ { \n` +
            ftdecl +
            `    inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
            `        ${ttid.bsqtypeid},\n` +
            `        ${ttid.bytesize},\n` +
            `        ${ttid.slotcount},\n` +
            `        LayoutTag::Value,\n` +
            `        ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"},\n` +
            `        nullptr,\n` +
            `        0,\n` +
            `        g_ftable_${ctname},\n` +
            `        2,\n` +
            `        TypeOpDispatchInfo{ (ValidatingConstructorFp)nullptr, (JSONParseToBSQFp)&jsonParseToBSQ_Option<${oftt}>, (ParseToBSQFp)&parseToBSQ_Option<${oftt}>, (BSQToJSONFp)&bsqToJSON_Option<${oftt}>, (BSQToBAPIFp)&bsqToBAPI_Option<${oftt}>, (DisplayValueFp)&displayValue_Option<${oftt}> },\n` +
            `        "${tdecl.tkey}",\n` +
            `        ${ttid.quickrelease}\n` +
            `    };\n` +
            `}`;
    }

    private emitAPIResultConceptTypeInfoDecl(tdecl: IRAbstractConceptTypeDecl): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey); 

        const uctname = TransformCPPNameManager.generateNameForUnionType(tdecl.tkey);

        return `namespace ᐸRuntimeᐳ { \n` +
            `    inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
            `        ${ttid.bsqtypeid},\n` +
            `        ${ttid.bytesize},\n` +
            `        ${ttid.slotcount},\n` +
            `        LayoutTag::Value,\n` +
            `        ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"},\n` +
            `        nullptr,\n` +
            `        0,\n` +
            `        nullptr,\n` +
            `        0,\n` +
            `        TypeOpDispatchInfo{ (ValidatingConstructorFp)nullptr, (JSONParseToBSQFp)&jsonParseToBSQ_APIResultConcept<${uctname}>, (ParseToBSQFp)&parseToBSQ_APIResultConcept<${uctname}>, (BSQToJSONFp)&bsqToJSON_APIResultConcept<${uctname}>, (BSQToBAPIFp)&bsqToBAPI_APIResultConcept<${uctname}>, (DisplayValueFp)&displayValue_APIResultConcept<${uctname}> },\n` +
            `        "${tdecl.tkey}",\n` +
            `        ${ttid.quickrelease}\n` +
            `    };\n` +
            `}`;
    }

    private emitConceptTypeInfoDecl(tdecl: IRAbstractConceptTypeDecl): string {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkey); 

        const uctname = TransformCPPNameManager.generateNameForUnionType(tdecl.tkey);

        return `namespace ᐸRuntimeᐳ { \n` +
            `    inline constexpr TypeInfo g_typeinfo_${ctname} = {\n` +
            `        ${ttid.bsqtypeid},\n` +
            `        ${ttid.bytesize},\n` +
            `        ${ttid.slotcount},\n` +
            `        LayoutTag::Value,\n` +
            `        ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"},\n` +
            `        nullptr,\n` +
            `        0,\n` +
            `        nullptr,\n` +
            `        0,\n` +
            `        TypeOpDispatchInfo{ (ValidatingConstructorFp)nullptr, (JSONParseToBSQFp)&jsonParseToBSQ_Concept<${uctname}>, (ParseToBSQFp)&parseToBSQ_Concept<${uctname}>, (BSQToJSONFp)&bsqToJSON_Concept<${uctname}>, (BSQToBAPIFp)&bsqToBAPI_Concept<${uctname}>, (DisplayValueFp)&displayValue_Concept<${uctname}> },\n` +
            `        "${tdecl.tkey}",\n` +
            `        ${ttid.quickrelease}\n` +
            `    };\n` +
            `}`;
    }

    private emitRegexInfos(cregexs: IRCRegex[], uregexs: IRURegex[]): [string, string] {
        const redecl = `namespace ᐸRuntimeᐳ {\n` +
        `    extern std::array<boost::regex, ${cregexs.length}> g_cregexs;\n` +
        `    extern std::array<boost::u32regex, ${uregexs.length}> g_uregexs;\n` +
        `}`;

        const cflags = "boost::regex_constants::ECMAScript | boost::regex_constants::nosubs | boost::regex_constants::optimize";
        const uflags = "boost::regex_constants::ECMAScript | boost::regex_constants::nosubs | boost::regex_constants::optimize";
        const crecpp = cregexs.map((re) => `boost::regex(std::string{"${re.cppregex.replace(/\\/g, '\\\\')}"}, ${cflags})`);
        const urecpp = uregexs.map((re) => `boost::make_u32regex(std::u32string{U"${re.cppregex.replace(/\\/g, '\\\\')}"}, ${uflags})`);

        const redef = `namespace ᐸRuntimeᐳ {\n` +
        `    std::array<boost::regex, ${cregexs.length}> g_cregexs = { ${crecpp.join(", ")} };\n` +
        `    std::array<boost::u32regex, ${uregexs.length}> g_uregexs = { ${urecpp.join(", ")} };\n` +
        `}`;

        return [redecl, redef];
    }

    private emitEnumTypeDeclInfo(eenum: IREnumTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(eenum.tkey);

        const edecl = `class ${ctname} {\n` +
        `public:\n` +
        `    uint64_t value;\n\n` +
        `${eenum.members.map((mem) => `    static constinit ${ctname} ${TransformCPPNameManager.convertIdentifier(mem)};`).join("\n")}\n\n` +
        `    friend Bool operator==(const ${ctname}& lhs, const ${ctname}& rhs) { return ᐸRuntimeᐳ::XBool::from(lhs.value == rhs.value); }\n` +
        `    friend Bool operator<(const ${ctname}& lhs, const ${ctname}& rhs) { return ᐸRuntimeᐳ::XBool::from(lhs.value < rhs.value); }\n` +
        `    friend Bool operator>(const ${ctname}& lhs, const ${ctname}& rhs) { return ᐸRuntimeᐳ::XBool::from(rhs.value < lhs.value); }\n` +
        `    friend Bool operator!=(const ${ctname}& lhs, const ${ctname}& rhs) { return ᐸRuntimeᐳ::XBool::from(!(lhs.value == rhs.value)); }\n` +
        `    friend Bool operator<=(const ${ctname}& lhs, const ${ctname}& rhs) { return ᐸRuntimeᐳ::XBool::from(!(rhs.value < lhs.value)); }\n` +
        `    friend Bool operator>=(const ${ctname}& lhs, const ${ctname}& rhs) { return ᐸRuntimeᐳ::XBool::from(!(lhs.value < rhs.value)); }\n` +
        '\n' +
        `    constexpr static const char* BSQ_members[${eenum.members.length}] = { ${eenum.members.map((mem) => `"${mem}"`).join(", ")} };\n` +
        `};`;

        const consdecl = `inline void validatingConstructor_${ctname}(void** args, void* trgt) { *(${ctname}*)trgt = ${ctname}{*((uint64_t*)args[0])}; }\n`;

        const mdecls = `${eenum.members.map((mem, ii) => `${ctname} ${ctname}::${TransformCPPNameManager.convertIdentifier(mem)} = ${ctname}{${ii}};`).join("\n")}\n`;

        return [
            [edecl, consdecl, this.emitEnumTypeInfoDecl(eenum)].join("\n"), 
            [mdecls].join("\n")
        ];
    }

    private emitGeneralTypeDeclInfo(tdecl: IRTypedeclAbstractTypeDecl, chkextra: string[] | undefined): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ctrepr = this.typeInfoManager.emitTypeAsStd(tdecl.tkey);

        const voptt = this.typeInfoManager.emitTypeAsStd(tdecl.valuetype.tkeystr);
        const valuetype = this.typeInfoManager.emitTypeAsMemberField(tdecl.valuetype.tkeystr);

        const vfuncinfo = tdecl.invariants.map((inv) => this.emitInvariantFunction(inv, tdecl, [{pname: "$value", ptype: tdecl.valuetype}]));
        const valfuncinfo = tdecl.validates.map((val) => this.emitValidateFunction(val, tdecl, [{pname: "$value", ptype: tdecl.valuetype}]));

        const tclass = `class ${ctname} {\n` +
            `public:\n` +
            `    ${valuetype} value;\n` +
            `    //All constructor and assignment defaults\n` +
            ((tdecl.iskeytype || tdecl.isnumerictype) ? 
            `    friend Bool operator==(const ${ctrepr}& lhs, const ${ctrepr}& rhs) { return lhs.value == rhs.value; }\n` +
            `    friend Bool operator<(const ${ctrepr}& lhs, const ${ctrepr}& rhs) { return lhs.value < rhs.value; }\n` +
            `    friend Bool operator>(const ${ctrepr}& lhs, const ${ctrepr}& rhs) { return rhs.value < lhs.value; }\n` +
            `    friend Bool operator!=(const ${ctrepr}& lhs, const ${ctrepr}& rhs) { return !(lhs.value == rhs.value); }\n` +
            `    friend Bool operator<=(const ${ctrepr}& lhs, const ${ctrepr}& rhs) { return !(rhs.value < lhs.value); }\n` +
            `    friend Bool operator>=(const ${ctrepr}& lhs, const ${ctrepr}& rhs) { return !(lhs.value < rhs.value); }\n` :
            "") +
            `};`;

        const typeinfodecl = this.emitTypeDeclTypeInfoDecl(tdecl);

        if(vfuncinfo.length === 0 && valfuncinfo.length === 0 && chkextra === undefined) {
            const consdecl = `inline void validatingConstructor_${ctname}(void** args, void* trgt) { *(${ctname}*)trgt = ${ctname}{*((${voptt}*)args[0])}; }\n`;

            return [
                [tclass, consdecl, typeinfodecl].join("\n"), 
                ""
            ];
        }
        else {
            const ivdecls = [...vfuncinfo.map((vf) => vf[0]), ...valfuncinfo.map((vf) => vf[0])];
            const ivdefs = [...vfuncinfo.map((vf) => vf[1]), ...valfuncinfo.map((vf) => vf[1])];

            const allchks = [
                ...(chkextra || []),
                ...tdecl.allInvariants.map((inv) => {
                    const ifname = TransformCPPNameManager.generateNameForInvariantFunction(inv.containingtype.tkeystr, inv.ii);
                    return `${RUNTIME_NAMESPACE}::bsq_validate((bool)${ifname}(vv), "BAPI -> BSQ", 0, nullptr, "Invariant check failed");`;
                }),
                ...tdecl.allValidates.map((val) => {
                    const vfname = TransformCPPNameManager.generateNameForValidateFunction(val.containingtype.tkeystr, val.ii);
                    return `${RUNTIME_NAMESPACE}::bsq_validate((bool)${vfname}(vv), "BAPI -> BSQ", 0, nullptr, "Validation check failed");`;
                })
            ].join("\n    ");

            const consdecl = `inline void validatingConstructor_${ctname}(void** args, void* trgt) {\n` +
            `    ${voptt} vv = *((${voptt}*)args[0]);\n` +
            `    ${allchks}\n\n` +
            `    *(${ctname}*)trgt = ${ctname}{vv};\n` +
            `}\n`;

            return [
                [tclass, ivdecls, consdecl, typeinfodecl].join("\n"), 
                [ivdefs].join("\n")
            ];
        }
    }

    private emitTypeDeclTypeDeclNumericInfo(tdecl: IRTypedeclBoundedTypeDecl): [string, string] {
        const echks: string[] = [];
        if(tdecl.rngchk !== undefined) {
            if(tdecl.rngchk.min === undefined) {
                echks.push(`${RUNTIME_NAMESPACE}::bsq_validate((bool)(vv <= ${this.emitIRImmediateExpression(tdecl.rngchk.max as IRImmediateExpression)}), "BAPI -> BSQ", 0, nullptr, "Range check failed");`);
            }
            else if(tdecl.rngchk.max === undefined) {
                echks.push(`${RUNTIME_NAMESPACE}::bsq_validate((bool)(${this.emitIRImmediateExpression(tdecl.rngchk.min as IRImmediateExpression)} <= vv), "BAPI -> BSQ", 0, nullptr, "Range check failed");`);
            }
            else {
                echks.push(`${RUNTIME_NAMESPACE}::bsq_validate((bool)(${this.emitIRImmediateExpression(tdecl.rngchk.min)} <= vv) & (bool)(vv <= ${this.emitIRImmediateExpression(tdecl.rngchk.max)}), "BAPI -> BSQ", 0, nullptr, "Range check failed");`);
            }
        }

        return this.emitGeneralTypeDeclInfo(tdecl, echks);
    }

    private emitCStringTypeDeclInfo(tcstr: IRTypedeclCStringTypeDecl): [string, string] {
        let echks: string[] = [];
        if(tcstr.rngchk !== undefined) {
            if(tcstr.rngchk.min === undefined) {
                echks.push(`${RUNTIME_NAMESPACE}::bsq_validate((bool)(ᐸRuntimeᐳ::XNat{vv.size()} <= ${this.emitIRImmediateExpression(tcstr.rngchk.max as IRImmediateExpression)}), "BAPI -> BSQ", 0, nullptr, "Range check failed");`);
            }
            else if(tcstr.rngchk.max === undefined) {
                echks.push(`${RUNTIME_NAMESPACE}::bsq_validate((bool)(${this.emitIRImmediateExpression(tcstr.rngchk.min as IRImmediateExpression)} <= ᐸRuntimeᐳ::XNat{vv.size()}), "BAPI -> BSQ", 0, nullptr, "Range check failed");`);
            }
            else {
                echks.push(`${RUNTIME_NAMESPACE}::bsq_validate((bool)(${this.emitIRImmediateExpression(tcstr.rngchk.min)} <= ᐸRuntimeᐳ::XNat{vv.size()}) & (bool)(ᐸRuntimeᐳ::XNat{vv.size()} <= ${this.emitIRImmediateExpression(tcstr.rngchk.max)}), "BAPI -> BSQ", 0, nullptr, "Range check failed");`);
            }
        }
        if(tcstr.rechk !== undefined) {
            echks.push(`${RUNTIME_NAMESPACE}::bsq_validate(boost::regex_match(vv.begin(), vv.end(), ᐸRuntimeᐳ::g_cregexs[${tcstr.rechk.regexID}]), "BAPI -> BSQ", 0, nullptr, "Regex check failed");`);
        }

        return this.emitGeneralTypeDeclInfo(tcstr, echks);
    }

    private emitStringTypeDeclInfo(tstr: IRTypedeclStringTypeDecl): [string, string] {
        let echks: string[] = [];
        if(tstr.rngchk !== undefined) {
            if(tstr.rngchk.min === undefined) {
                echks.push(`${RUNTIME_NAMESPACE}::bsq_validate((bool)(ᐸRuntimeᐳ::XNat{vv.size()} <= ${this.emitIRImmediateExpression(tstr.rngchk.max as IRImmediateExpression)}), "BAPI -> BSQ", 0, nullptr, "Range check failed");`);
            }
            else if(tstr.rngchk.max === undefined) {
                echks.push(`${RUNTIME_NAMESPACE}::bsq_validate((bool)(${this.emitIRImmediateExpression(tstr.rngchk.min as IRImmediateExpression)} <= ᐸRuntimeᐳ::XNat{vv.size()}), "BAPI -> BSQ", 0, nullptr, "Range check failed");`);
            }
            else {
                echks.push(`${RUNTIME_NAMESPACE}::bsq_validate((bool)(${this.emitIRImmediateExpression(tstr.rngchk.min)} <= ᐸRuntimeᐳ::XNat{vv.size()}) & (bool)(ᐸRuntimeᐳ::XNat{vv.size()} <= ${this.emitIRImmediateExpression(tstr.rngchk.max)}), "BAPI -> BSQ", 0, nullptr, "Range check failed");`);
            }
        }
        if(tstr.rechk !== undefined) {
            echks.push(`${RUNTIME_NAMESPACE}::bsq_validate(boost::regex_match(vv.begin(), vv.end(), ᐸRuntimeᐳ::g_uregexs[${tstr.rechk.regexID}]), "BAPI -> BSQ", 0, nullptr, "Regex check failed");`);
        }

        return this.emitGeneralTypeDeclInfo(tstr, echks);
    }

    private emitFCStringDefInfo(tfcstr: IRLiteralFormatCStringExpression[]): string {
        const ddefs = tfcstr.map((def) => {
            const fmts = def.fmts.map((ff) => {
                if(ff instanceof IRFormatStringTextComponent) {
                    return `std::make_pair(0, ${this.escapeLiteralCString(ff.bytes)[0]})`;
                }
                else {
                    const ffarg = ff as IRFormatStringArgComponent;
                    return `std::make_pair(${ffarg.aidx}, nullptr)`;
                }
            });

            const cmpsize = def.fmts.filter((ff) => ff instanceof IRFormatStringTextComponent).reduce((acc, ff) => acc + ff.bytes.length, 0);

            return `        XFCStringRepr{ { ${fmts.join(", ")} }, ${cmpsize}, ${def.fmtid} }`;
        });

        if(ddefs.length === 0) {
            return "namespace ᐸRuntimeᐳ { std::vector<XFCStringRepr> XFCString::g_formatStringReprs = {}; }";
        }
        else {
            return `namespace ᐸRuntimeᐳ {\n` +
            `    std::vector<XFCStringRepr> XFCString::g_formatStringReprs = {\n` +
            ddefs.join(",\n") + "\n" +
            `    };\n` +
            `}`;
        }
    }

    private emitFStringDefInfo(tfstr: IRLiteralFormatStringExpression[]): string {
        const ddefs = tfstr.map((def) => {
            const fmts = def.fmts.map((ff) => {
                if(ff instanceof IRFormatStringTextComponent) {
                    return `std::make_pair(0, ${this.escapeLiteralString(ff.bytes)[0]})`;
                }
                else {
                    const ffarg = ff as IRFormatStringArgComponent;
                    return `std::make_pair(${ffarg.aidx}, nullptr)`;
                }
            });

            const cmpsize = def.fmts.filter((ff) => ff instanceof IRFormatStringTextComponent).reduce((acc, ff) => acc + ff.bytes.length, 0);

            return `        XFStringRepr{ { ${fmts.join(", ")} }, ${cmpsize}, ${def.fmtid} }`;
        });

        if(ddefs.length === 0) {
            return "namespace ᐸRuntimeᐳ { std::vector<XFStringRepr> XFString::g_formatStringReprs = {}; }";
        }
        else {
            return `namespace ᐸRuntimeᐳ {\n` +
            `    std::vector<XFStringRepr> XFString::g_formatStringReprs = {\n` +
            ddefs.join(",\n") + "\n" +
            `    };\n` +
            `}`;
        }
    }

    private emitEListTypeInfo(elist: IREListTypeSignature): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(elist.tkeystr);
        const ttid = this.typeInfoManager.getTypeInfo(elist.tkeystr);

        const ftypes = elist.entries.map((entry) => {
            return this.typeInfoManager.emitTypeAsStd(entry.tkeystr);
        });

        const fentries = elist.entries.map((entry, idx) => {
            const ettid = this.typeInfoManager.getTypeInfo(entry.tkeystr);
            return `{ -${idx + 1}, ${ettid.bsqtypeid}, 0, 0, nullptr, "${idx}", "${idx}" }`;
        });

        const ttdecl = `namespace ᐸRuntimeᐳ {\n` +
            `    inline constexpr TypeLayoutInfo g_ftable_${ctname}[${elist.entries.length}] = { ${fentries.join(", ")} };\n` +
            `    inline constexpr TypeInfo g_typeinfo_${ctname} = g_typeinfo_EList${elist.entries.length}_generate<${ftypes.join(", ")}>(${ttid.bsqtypeid}, g_ftable_${ctname}, ${ttid.ptrmask !== undefined ? ('"' + ttid.ptrmask + '"') : "nullptr"}, "${elist.tkeystr}");\n` +
            `}`;

        return [
            ttdecl, 
            ""
        ];
    }

    private emitSomeTypeInfo(tdecl: IRSomeTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const voptt = this.typeInfoManager.emitTypeAsStd(tdecl.ttype.tkeystr);
        
        const declusing = `using ${ctname} = ${RUNTIME_NAMESPACE}::XSome<${voptt}>;`;
        const decltypeinfo = this.emitSomeTypeInfoDecl(tdecl);

        return [
            [declusing, decltypeinfo].join("\n"),
            ""
        ];
    }

    private emitOkTypeInfo(tdecl: IROkTypeDecl): [string, string] {
        assert(false, "CPPEmitter: need to implement ok type decl emission");
    }

    private emitFailTypeInfo(tdecl: IRFailTypeDecl): [string, string] {
        assert(false, "CPPEmitter: need to implement fail type decl emission");
    }

    private emitIRAPIEntityGeneral(tdecl: IRAPIResultEntityTypeDecl, ttype: IRTypeSignature, kind: string): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);

        const voptt = this.typeInfoManager.emitTypeAsStd(ttype.tkeystr);
        
        const declusing = `using ${ctname} = ${RUNTIME_NAMESPACE}::XAPIResultEntityValueWTag<${voptt}, ${RUNTIME_NAMESPACE}::XAPIResultKind::${kind}>;`;
        const decltypeinfo = this.emitAPIResultEntityTypeInfoDecl(tdecl, kind);
        
        return [
            [declusing, decltypeinfo].join("\n"),
            ""
        ];
    }

    private emitIRAPIErrorTypeInfo(tdecl: IRAPIErrorTypeDecl): [string, string] {
        return this.emitIRAPIEntityGeneral(tdecl, tdecl.ttype, "Error");
    }

    private emitIRAPIRejectedTypeInfo(tdecl: IRAPIRejectedTypeDecl): [string, string] {
        return this.emitIRAPIEntityGeneral(tdecl, tdecl.ttype, "Rejected");
    }

    private emitIRAPIDeniedTypeInfo(tdecl: IRAPIDeniedTypeDecl): [string, string] {
        return this.emitIRAPIEntityGeneral(tdecl, tdecl.ttype, "Denied");
    }

    private emitIRAPIDroppedTypeInfo(tdecl: IRAPIDroppedTypeDecl): [string, string] {
        return this.emitIRAPIEntityGeneral(tdecl, tdecl.ttype, "Dropped");
    }

    private emitIRAPISuccessTypeInfo(tdecl: IRAPISuccessTypeDecl): [string, string] {
        return this.emitIRAPIEntityGeneral(tdecl, tdecl.ttype, "Success");
    }

    private emitMapEntryTypeInfo(tdecl: IRMapEntryTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);

        const kt = this.typeInfoManager.emitTypeAsStd(tdecl.ktype.tkeystr);
        const vt = this.typeInfoManager.emitTypeAsStd(tdecl.vtype.tkeystr);
        
        const declusing = `using ${ctname} = ${RUNTIME_NAMESPACE}::XMapEntry<${kt}, ${vt}>;`;
        const decltypeinfo = this.emitMapEntryInfoDecl(tdecl);

        return [
            [declusing, decltypeinfo].join("\n"),
            ""
        ];
    }

    private emitListTypeInfo(tdecl: IRListTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const tinfo = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const voft = this.typeInfoManager.emitTypeAsStd(tdecl.oftype.tkeystr);
        
        const declusing = `using ${ctname} = ${RUNTIME_NAMESPACE}::XList<${voft}, ${tinfo.bsqtypeid}>;`;
        const [decltypeinfo, deftypeinfo] = this.emitListTypeInfoDecl(tdecl);
        
        return [
            [declusing, decltypeinfo].join("\n"),
            deftypeinfo
        ];
    }

    private emitSetTypeInfo(tdecl: IRSetTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const tinfo = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const velt = this.typeInfoManager.emitTypeAsStd(tdecl.oftype.tkeystr);
        
        const declusing = `using ${ctname} = ${RUNTIME_NAMESPACE}::XSetT<${velt}, ${tinfo.bsqtypeid}>;`;
        const [decltypeinfo, deftypeinfo] = this.emitSetTypeInfoDecl(tdecl);

        return [
            [declusing, decltypeinfo].join("\n"),
            deftypeinfo
        ];
    }

    private emitMapTypeInfo(tdecl: IRMapTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const tinfo = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        const ktype = this.typeInfoManager.emitTypeAsStd(tdecl.ktype.tkeystr);
        const vtype = this.typeInfoManager.emitTypeAsStd(tdecl.vtype.tkeystr);
        
        const declusing = `using ${ctname} = ${RUNTIME_NAMESPACE}::XMapKV<${ktype}, ${vtype}, ${tinfo.bsqtypeid}>;`;
        const [decltypeinfo, deftypeinfo] = this.emitMapTypeInfoDecl(tdecl);
        
        return [
            [declusing, decltypeinfo].join("\n"),
            deftypeinfo
        ];
    }

    private emitOptionTypeInfo(tdecl: IROptionTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const voptt = this.typeInfoManager.emitTypeAsStd(tdecl.ttype.tkeystr);
        
        const declusing = `using ${ctname} = ${RUNTIME_NAMESPACE}::XOption<${voptt}>;`;
        const decltypeinfo = this.emitOptionTypeInfoDecl(tdecl);
        
        const sometypeinfo = TransformCPPNameManager.generateTypeInfoNameForTypeKey(tdecl.sometype.tkeystr);
        const defstatic = `namespace ᐸRuntimeᐳ {\n` +
        `    template<> const TypeInfo* XOption<${voptt}>::s_someTypeInfo = &${sometypeinfo};\n` +
        `}`;

        return [
            [declusing, decltypeinfo].join("\n"),
            defstatic
        ];
    }

    private emitResultTypeInfo(tdecl: IRResultTypeDecl): [string, string] {
        assert(false, "CPPEmitter: need to implement result type decl emission");
    }

    private emitAPIResultTypeInfo(tdecl: IRAPIResultTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const uctname = TransformCPPNameManager.generateNameForUnionType(tdecl.tkey);
        
        const uoptions = [tdecl.errortype, tdecl.rejectedtype, tdecl.deniedtype, tdecl.droppedtype, tdecl.successtype];
        const uopts = uoptions.map((opt) => {
            const ftype = this.typeInfoManager.emitTypeAsMemberField(opt.tkeystr);
            const fname = TransformCPPNameManager.generateNameForUnionMember(opt.tkeystr);
            return `    ${ftype} ${fname};`;
        });
        const ucons = uoptions.map((opt) => {
            const argtype = this.typeInfoManager.emitTypeAsParameter(opt.tkeystr, false, false);
            const umember = TransformCPPNameManager.generateNameForUnionMember(opt.tkeystr);
            return `    ${uctname}(${argtype} v) : ${umember}{v} { }`;
        });

        const declunion = `union ${uctname} {\n` +
        `    std::array<uint8_t, ${this.typeInfoManager.getTypeInfo(tdecl.tkey).bytesize - 8}> upunning;\n` +
        `${uopts.join("\n")}\n` +
        `    ${uctname}() : upunning{} { ; };\n` +
        `    ${uctname}(const ${uctname}& other) = default;\n` +
        `    ${uctname}& operator=(const ${uctname}& other) { if(this == &other) { return *this; } this->upunning = other.upunning; return *this; }\n` +
        `    const uint8_t* getUP() const { return this->upunning.data(); }\n` +
        `    uint8_t* getUP() { return this->upunning.data(); }\n` +
        `${ucons.join("\n")}\n` +
        `};`;

        const ccons = uoptions.map((opt) => {
            const argtype = this.typeInfoManager.emitTypeAsParameter(opt.tkeystr, false, false);
            const typeinfo = TransformCPPNameManager.generateTypeInfoNameForTypeKey(opt.tkeystr);
            return `    ${ctname}(${argtype} v) : uval(${RUNTIME_NAMESPACE}::BoxedUnion<${uctname}>(&${typeinfo}, ${uctname}{v})) { ; }`;
        });

        const declconcept = `class ${ctname} {\n` +
        `public:\n` +
        `    ${RUNTIME_NAMESPACE}::BoxedUnion<${uctname}> uval;\n\n` +
        `    ${ctname}() = default;\n` +
        `    ${ctname}(const ${RUNTIME_NAMESPACE}::BoxedUnion<${uctname}>& v) : uval{v} { ; };\n` +
        `    ${ctname}(const ${ctname}& other) = default;\n\n` +
        '    template<typename T, typename TC> T convert() const { return T{this->uval.convert<TC>()}; }\n' +
        '    template<typename T, size_t idx> inline T accessfield() const { return this->uval.accessfield<T, idx>(); }\n' +
        '    //TODO: implement access field truly virtual -- with dynamic field offset lookup \n\n' +
        `${ccons.join("\n")}\n` +
        `};`;
        const decltypeinfo = this.emitAPIResultConceptTypeInfoDecl(tdecl);

        return [
            [declunion, declconcept, decltypeinfo].join("\n"),
            ""
        ];
    }

    private emitStdCommonEntityTypeInfo(tdecl: IRAbstractEntityTypeDecl, tlinfo: TypeInfo, isRef: boolean): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const ctrepr = this.typeInfoManager.emitTypeAsStd(tdecl.tkey);

        let vvcons: [string, string];
        if(tlinfo.tag === LayoutTag.Value) {
            vvcons = [`${ctname}{`, `}`];
        }
        else {
            vvcons = [`ᐸRuntimeᐳ::${ctname}_allocator.allocate(` , ")"];
        }
        
        const iifieldargl = tdecl.saturatedBFieldInfo.map((bf) => { return {pname: `${TransformCPPNameManager.convertIdentifier("$" + bf.fname)}`, ptype: bf.ftype}; }); 
        const vfuncinfo = tdecl.invariants.map((inv) => this.emitInvariantFunction(inv, tdecl, iifieldargl));
        const valfuncinfo = tdecl.validates.map((val) => this.emitValidateFunction(val, tdecl, iifieldargl));

        const fdecllist = tdecl.saturatedBFieldInfo.map((bf) => {
            const ftypstr = this.typeInfoManager.emitTypeAsMemberField(bf.ftype.tkeystr);
            const fname = TransformCPPNameManager.convertIdentifier(bf.fname);
            return `    ${ftypstr} ${fname};`;
        });
        const tclass = `class ${ctname} {\n` +
            `public:\n` +
            (tdecl.saturatedBFieldInfo.length !== 0 ? `${fdecllist.join("    \n")}\n` : "    uint64_t padding; // Special case: no fields\n") +
            `    //All constructor and assignment defaults\n` +
            `};`;

        let typeinfodecl: string;
        let typeinfodef: string;
        if(isRef) {
            [typeinfodecl, typeinfodef] = this.emitEntityTypeInfoWAllocInfo(tdecl);
        }
        else {
            typeinfodecl = this.emitEntityTypeInfoDecl(tdecl);
            typeinfodef = "//No allocator needed for value type";
        }

        const hasdefaults = tdecl.saturatedBFieldInfo.some((bf) => {
            const cftype = this.irasm.alltypes.get(bf.containingtype.tkeystr) as IRAbstractNominalTypeDecl;
            const ff = cftype.fields.find((f) => f.fkey === bf.fkey) as IRMemberFieldDecl;
            return ff.defaultValue !== undefined;
        });

        let bfinits: string[];
        let consargs: string[];
        if(!hasdefaults) {
            bfinits = [];

            consargs = tdecl.saturatedBFieldInfo.map((bf, ii) => {
                const ftypeof = this.typeInfoManager.emitTypeAsStd(bf.ftype.tkeystr);
                return `*((${ftypeof}*)(argptrs[${ii}]))`;
            });
        }
        else {
            //TODO: eventually we need to use dependency order here -- but right now assume life is not too hard

            const bfknown = tdecl.saturatedBFieldInfo.filter((bf) => {
                const cftype = this.irasm.alltypes.get(bf.containingtype.tkeystr) as IRAbstractNominalTypeDecl;
                const ff = cftype.fields.find((f) => f.fkey === bf.fkey) as IRMemberFieldDecl;
                return ff.defaultValue === undefined;
            });

            const bfconst = tdecl.saturatedBFieldInfo.filter((bf) => {
                const cftype = this.irasm.alltypes.get(bf.containingtype.tkeystr) as IRAbstractNominalTypeDecl;
                const ff = cftype.fields.find((f) => f.fkey === bf.fkey) as IRMemberFieldDecl;
                return ff.defaultValue !== undefined && ff.defaultValue.isconst;
            });

            const bfrest = tdecl.saturatedBFieldInfo.filter((bf) => {
                const cftype = this.irasm.alltypes.get(bf.containingtype.tkeystr) as IRAbstractNominalTypeDecl;
                const ff = cftype.fields.find((f) => f.fkey === bf.fkey) as IRMemberFieldDecl;
                return ff.defaultValue !== undefined && !ff.defaultValue.isconst;
            });

            bfinits = [...bfconst, ...bfknown, ...bfrest].map((bf) => {
                const ii = tdecl.saturatedBFieldInfo.findIndex((f) => f.fkey === bf.fkey);
                const ftypeof = this.typeInfoManager.emitTypeAsStd(bf.ftype.tkeystr);

                const cftype = this.irasm.alltypes.get(bf.containingtype.tkeystr) as IRAbstractNominalTypeDecl;
                const ff = cftype.fields.find((f) => f.fkey === bf.fkey) as IRMemberFieldDecl;

                const dfname = TransformCPPNameManager.convertIdentifier("$" + bf.fname)
                if(ff.defaultValue === undefined) {
                    return `        auto ${dfname} = *((${ftypeof}*)(argptrs[${ii}]));`;
                }
                else {
                    const vval = this.emitIRSimpleExpression(ff.defaultValue.value, true);

                    if(ff.defaultValue.isconst) {
                        return `        auto ${dfname} = argptrs[${ii}] == nullptr ? ${vval} : *((${ftypeof}*)(argptrs[${ii}]));`;
                    }
                    else {
                        const stmts = this.emitStatementList(ff.defaultValue.stmts, undefined, [` ${dfname} = ${vval};` ], undefined)
                        return `        ${ftypeof} ${dfname}; if(argptrs[${ii}] == nullptr) { ${stmts} } else { ${dfname} = *((${ftypeof}*)(argptrs[${ii}])); }`;
                    }
                }
            });

            consargs = tdecl.saturatedBFieldInfo.map((bf) => TransformCPPNameManager.convertIdentifier("$" + bf.fname));
        }
        
        if(vfuncinfo.length === 0 && valfuncinfo.length === 0) {
            const checkedconsdef = `namespace ${RUNTIME_NAMESPACE} {\n` +
                `    void validatingConstructor_${ctname}(void** argptrs, void* resptr) {\n` +
                `${bfinits.join("\n")}${bfinits.length !== 0 ? "\n\n" : ""}` +
                `        *((${ctrepr}*)resptr) = ${vvcons[0]} ${consargs.join(", ")} ${vvcons[1]};\n` +
            `    }\n` +
            `}\n`;

            return [
                [tclass, typeinfodecl].join("\n"), 
                [typeinfodef, checkedconsdef].join("\n")
            ];
        }
        else {
            const ivdecls = [...vfuncinfo.map((vf) => vf[0]), ...valfuncinfo.map((vf) => vf[0])].join("\n");
            const ivdefs = [...vfuncinfo.map((vf) => vf[1]), ...valfuncinfo.map((vf) => vf[1])].join("\n");

            const allchks = [
                ...tdecl.allInvariants.map((inv) => {
                    const cttdecl = this.irasm.alltypes.get(inv.containingtype.tkeystr) as IRAbstractNominalTypeDecl;
                    const aargs = cttdecl.saturatedBFieldInfo.map((bf) => {
                        const aidx = tdecl.saturatedBFieldInfo.findIndex((fb) => fb.fkey === bf.fkey);
                        assert(aidx !== -1);

                        return consargs[aidx];
                    });

                    const ifname = TransformCPPNameManager.generateNameForInvariantFunction(inv.containingtype.tkeystr, inv.ii);
                    return `${RUNTIME_NAMESPACE}::bsq_validate((bool)${ifname}(${aargs.join(", ")}), "BAPI -> BSQ", 0, nullptr, "Validation check failed");`;
                }),
                ...tdecl.allValidates.map((val) => {
                    const cttdecl = this.irasm.alltypes.get(val.containingtype.tkeystr) as IRAbstractNominalTypeDecl;
                    const aargs = cttdecl.saturatedBFieldInfo.map((bf) => {
                        const aidx = tdecl.saturatedBFieldInfo.findIndex((fb) => fb.fkey === bf.fkey);
                        assert(aidx !== -1);

                        return consargs[aidx];
                    });

                    const vfname = TransformCPPNameManager.generateNameForValidateFunction(val.containingtype.tkeystr, val.ii);
                    return `${RUNTIME_NAMESPACE}::bsq_validate((bool)${vfname}(${aargs.join(", ")}), "BAPI -> BSQ", 0, nullptr, "Validation check failed");`;
                })
            ].join("\n        ");

            const checkedconsdef = `namespace ${RUNTIME_NAMESPACE} {\n` +
                `void validatingConstructor_${ctname}(void** argptrs, void* resptr) {\n` +
                `${bfinits.join("\n")}${bfinits.length !== 0 ? "\n\n        " : ""}` +
                `${allchks}\n\n` +
                `        *((${ctrepr}*)resptr) = ${vvcons[0]} ${consargs.join(", ")} ${vvcons[1]};\n` +
            `    }\n` +
            `}\n`;

            return [
                [tclass, typeinfodecl, ivdecls].join("\n"), 
                [typeinfodef, ivdefs, checkedconsdef].join("\n")
            ];
        }
    }

    private emitStdValueEntityTypeInfo(tdecl: IRAbstractEntityTypeDecl, tlinfo: TypeInfo): [string, string] {
        return this.emitStdCommonEntityTypeInfo(tdecl, tlinfo, false);
    }

    private emitStdRefEntityTypeInfo(tdecl: IRAbstractEntityTypeDecl, tlinfo: TypeInfo): [string, string] {
        return this.emitStdCommonEntityTypeInfo(tdecl, tlinfo, true);
    }

    private emitStdEntityTypeInfo(tdecl: IREntityTypeDecl): [string, string] {
        const tlayout = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        if(tlayout.tag === LayoutTag.Value) {
            return this.emitStdValueEntityTypeInfo(tdecl, tlayout);
        }
        else {
            return this.emitStdRefEntityTypeInfo(tdecl, tlayout);
        }
    }

    private emitDatatypeMemberEntityTypeDecl(tdecl: IRDatatypeMemberEntityTypeDecl): [string, string] {
        const tlayout = this.typeInfoManager.getTypeInfo(tdecl.tkey);

        if(tlayout.tag === LayoutTag.Value) {
            return this.emitStdValueEntityTypeInfo(tdecl, tlayout);
        }
        else {
            return this.emitStdRefEntityTypeInfo(tdecl, tlayout);
        }
    }

    private emitStdConceptTypeInfo(tdecl: IRAbstractConceptTypeDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        const uctname = TransformCPPNameManager.generateNameForUnionType(tdecl.tkey);
        
        const uoptions = this.irasm.concretesubtypes.get(tdecl.tkey) as IRTypeSignature[];
        const uopts = uoptions.map((opt) => {
            const ftype = this.typeInfoManager.emitTypeAsMemberField(opt.tkeystr);
            const fname = TransformCPPNameManager.generateNameForUnionMember(opt.tkeystr);
            return `    ${ftype} ${fname};`;
        });
        const ucons = uoptions.map((opt) => {
            const argtype = this.typeInfoManager.emitTypeAsParameter(opt.tkeystr, false, false);
            const umember = TransformCPPNameManager.generateNameForUnionMember(opt.tkeystr);
            return `    ${uctname}(${argtype} v) : ${umember}{v} { }`;
        });

        const declunion = `union ${uctname} {\n` +
        `    std::array<uint8_t, ${this.typeInfoManager.getTypeInfo(tdecl.tkey).bytesize - 8}> upunning;\n` +
        `${uopts.join("\n")}\n` +
        `    ${uctname}() : upunning{} { ; };\n` +
        `    ${uctname}(const ${uctname}& other) = default;\n` +
        `    ${uctname}& operator=(const ${uctname}& other) { if(this == &other) { return *this; } this->upunning = other.upunning; return *this; }\n` +
        `    const uint8_t* getUP() const { return this->upunning.data(); }\n` +
        `    uint8_t* getUP() { return this->upunning.data(); }\n` +
        `${ucons.join("\n")}\n` +
        `};`;

        const ccons = uoptions.map((opt) => {
            const argtype = this.typeInfoManager.emitTypeAsParameter(opt.tkeystr, false, false);
            const typeinfo = TransformCPPNameManager.generateTypeInfoNameForTypeKey(opt.tkeystr);
            return `    ${ctname}(${argtype} v) : uval(${RUNTIME_NAMESPACE}::BoxedUnion<${uctname}>(&${typeinfo}, ${uctname}{v})) { ; }`;
        });

        const declconcept = `class ${ctname} {\n` +
        `public:\n` +
        `    ${RUNTIME_NAMESPACE}::BoxedUnion<${uctname}> uval;\n\n` +
        `    ${ctname}() = default;\n` +
        `    ${ctname}(const ${RUNTIME_NAMESPACE}::BoxedUnion<${uctname}>& v) : uval{v} { ; };\n` +
        `    ${ctname}(const ${ctname}& other) = default;\n\n` +
        '    template<typename T, typename TC> T convert() const { return T{this->uval.convert<TC>()}; }\n' +
        '    template<typename T, size_t idx> inline T accessfield() const { return this->uval.accessfield<T, idx>(); }\n' +
        '    //TODO: implement access field truly virtual -- with dynamic field offset lookup \n\n' +
        `${ccons.join("\n")}\n` +
        `};`;
        const decltypeinfo = this.emitConceptTypeInfoDecl(tdecl);

        const iifieldargl = tdecl.saturatedBFieldInfo.map((bf) => { return {pname: `${TransformCPPNameManager.convertIdentifier("$" + bf.fname)}`, ptype: bf.ftype}; }); 
        const vfuncinfo = tdecl.invariants.map((inv) => this.emitInvariantFunction(inv, tdecl, iifieldargl));
        const valfuncinfo = tdecl.validates.map((val) => this.emitValidateFunction(val, tdecl, iifieldargl));

        const ivdecls = [...vfuncinfo.map((vf) => vf[0]), ...valfuncinfo.map((vf) => vf[0])].join("\n");
        const ivdefs = [...vfuncinfo.map((vf) => vf[1]), ...valfuncinfo.map((vf) => vf[1])].join("\n");

        return [
            [declunion, declconcept, decltypeinfo, ivdecls].join("\n"),
            ivdefs
        ];
    }

    private emitConceptTypeInfo(tdecl: IRConceptTypeDecl): [string, string] {
        return this.emitStdConceptTypeInfo(tdecl);
    }
     
    private emitDatatypeTypeDeclInfo(tdecl: IRDatatypeTypeDecl): [string, string] {
        return this.emitStdConceptTypeInfo(tdecl);
    }

    private emitFormatTypeInfo(tdecl: IRFormatTypeSignature): [string, string] {
        //just a using decl for now -- eventually we will need to support parsing and emitting of format types as well
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkeystr);
        const ttid = this.typeInfoManager.getTypeInfo(tdecl.tkeystr);

        let declusing = "";
        let decltype = "";
        if(tdecl instanceof IRFormatCStringTypeSignature) {
            declusing = `using ${ctname} = ${RUNTIME_NAMESPACE}::XFCString;`;
            decltype = `namespace ᐸRuntimeᐳ { inline constexpr TypeInfo g_typeinfo_${ctname} = g_typeinfo_FCString_generate(${ttid.bsqtypeid}, "${tdecl.tkeystr}"); }`;
        }
        else if(tdecl instanceof IRFormatStringTypeSignature) {
            declusing = `using ${ctname} = ${RUNTIME_NAMESPACE}::XFString;`;
            decltype = `namespace ᐸRuntimeᐳ { inline constexpr TypeInfo g_typeinfo_${ctname} = g_typeinfo_FString_generate(${ttid.bsqtypeid}, "${tdecl.tkeystr}"); }`;
        }
        else {
            assert(false, "CPPEmitter: unknown format type signature emission for key " + tdecl.tkeystr);
        }
        
        return [
            [declusing, decltype].join("\n"), 
            "//TODO: need to implement format type info emission"
        ];
    }

    private emitLambdaParameterPackTypeInfo(tdecl: IRLambdaParameterPackTypeSignature): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkeystr);
        const ddecl = this.irasm.alllambdas.get(tdecl.tkeystr) as IRLambdaParameterPackDecl;
        
        const fdecls = ddecl.stdvalues.map((stdv) => {
            const vname = TransformCPPNameManager.convertIdentifier(stdv.vname);
            const vtype = this.typeInfoManager.emitTypeAsMemberField(stdv.vtype.tkeystr);
            return `    ${vtype} ${vname};`;
        });

        const ldecls = ddecl.lambdavalues.map((lambdav) => {
            const vname = TransformCPPNameManager.convertIdentifier(lambdav.lname);
            const vtype = TransformCPPNameManager.convertTypeKey(lambdav.ltypekey) + "_ldata_";
            return `    ${vtype} ${vname};`;
        });

        const ldatadecl = `struct ${ctname}_ldata_ {\n` +
        (fdecls.length !== 0 ? fdecls.join("\n") + '\n' : '') +
        (ldecls.length !== 0 ? ldecls.join("\n") + '\n' : '') +
        '};';

        return [ldatadecl, ""];
    }

    private emitIRTaskDeclInfo(tdecl: IRTaskDecl): [string, string] {
        const ctname = TransformCPPNameManager.convertTypeKey(tdecl.tkey);
        
        const iifieldargl = tdecl.fields.map((bf) => { return {pname: `${TransformCPPNameManager.convertIdentifier("$" + bf.fname)}`, ptype: bf.declaredType}; }); 
        const vfuncinfo = tdecl.invariants.map((inv) => this.emitInvariantFunction(inv, tdecl, iifieldargl));
        const valfuncinfo = tdecl.validates.map((val) => this.emitValidateFunction(val, tdecl, iifieldargl));

        const fdecllist = tdecl.fields.map((bf) => {
            const ftypstr = this.typeInfoManager.emitTypeAsMemberField(bf.declaredType.tkeystr);
            const fname = TransformCPPNameManager.convertIdentifier(bf.fname);
            return `    ${ftypstr} ${fname};`;
        });
        const tclass = `class ${ctname} {\n` +
            `public:\n` +
            (tdecl.fields.length !== 0 ? `${fdecllist.join("    \n")}\n` : "    uint64_t padding; // Special case: no fields\n") +
            `    //All constructor and assignment defaults\n` +
            `};`;

        const ivdecls = [...vfuncinfo.map((vf) => vf[0]), ...valfuncinfo.map((vf) => vf[0])].join("\n");
        const ivdefs = [...vfuncinfo.map((vf) => vf[1]), ...valfuncinfo.map((vf) => vf[1])].join("\n");

        return [
            [tclass, ivdecls].join("\n"), 
            [ivdefs].join("\n")
        ];
    }

    //Emit the type declarations needed for the .h file
    private emitTypeDeclInfo(): [string, string] {
        const pdecls = "//Primitive decls\n\n" + this.irasm.primitives.map((pdecl) => {
            const tusing = `using ${pdecl.tkey} = ᐸRuntimeᐳ::X${pdecl.tkey};`;
            
            return [tusing].join("\n");
        }).join("\n\n");
        
        const [redecls, redefs] = this.emitRegexInfos(this.irasm.cregexps, this.irasm.uregexps);
        
        const enumdd = this.irasm.enums.map((eden) => this.emitEnumTypeDeclInfo(eden));

        const gtddd = this.irasm.simpletypedecls.map((tgtd) => this.emitGeneralTypeDeclInfo(tgtd, undefined));
        const btddd = this.irasm.boundedtypedecls.map((tgtd) => this.emitTypeDeclTypeDeclNumericInfo(tgtd));
        
        const cstringdd = this.irasm.cstringoftypedecls.map((tcstr) => this.emitCStringTypeDeclInfo(tcstr));
        const stringdd = this.irasm.stringoftypedecls.map((tstr) => this.emitStringTypeDeclInfo(tstr));

        const fcstringdd = this.emitFCStringDefInfo(this.irasm.formatcstrings);
        const fstringdd = this.emitFStringDefInfo(this.irasm.formatstrings);

        const sccfdecll = this.irasm.typedepcycles.flatMap((cycle) => {
            const etypes = cycle.filter((ct) => this.typeInfoManager.getTypeInfo(ct.tkeystr).tag === LayoutTag.Ref);
            return etypes.map((ct) => `class ${TransformCPPNameManager.convertTypeKey(ct.tkeystr)};`);
        });

        const sccftypeinfos = this.irasm.typedepcycles.flatMap((cycle) => {
            const etypes = cycle.filter((ct) => this.typeInfoManager.getTypeInfo(ct.tkeystr).tag === LayoutTag.Ref);
            return etypes.map((ct) => this.emitEntityTypeInfoWForwarDecl(this.irasm.alltypes.get(ct.tkeystr) as IREntityTypeDecl));
        });

        let sccfdecls: string[] = [];
        if(sccfdecll.length !== 0) {
            sccfdecls = [["//Forward decls for SCC cycles", ...sccfdecll, "", `namespace ᐸRuntimeᐳ {`, ...sccftypeinfos, `}`].join("\n")];
        }

        const allfdecls = this.irasm.typedepcycles.flat().filter((t) => this.typeInfoManager.getTypeInfo(t.tkeystr).tag === LayoutTag.Ref);
        const allftypes = this.irasm.typedeporder.filter((ttd) => allfdecls.some((fdecl) => fdecl.tkeystr === ttd.tkeystr));
        const allntypes = this.irasm.typedeporder.filter((ttd) => !allfdecls.some((fdecl) => fdecl.tkeystr === ttd.tkeystr));

        //reorder types in cycles to ignore any forward declared types
        let cycletypes = new Set<string>();
        this.irasm.typedepcycles.forEach((cycle) => {
            cycle.forEach((ct) => {
                cycletypes.add(ct.tkeystr);
            });
        });
        let posmap = new Map<string, number>();
        this.irasm.typedeporder.forEach((ttd, ii) => {
            posmap.set(ttd.tkeystr, ii);
        });

        allntypes.sort((a, b) => {
            if(!cycletypes.has(a.tkeystr) && !cycletypes.has(b.tkeystr)) {
                return (posmap.get(a.tkeystr) as number) - (posmap.get(b.tkeystr) as number);
            }
            else {
                const cycle = this.irasm.typedepcycles.find((cyc) => cyc.find((ct) => ct.tkeystr === a.tkeystr) && cyc.find((ct) => ct.tkeystr === b.tkeystr));
                if(cycle === undefined) {
                    return (posmap.get(a.tkeystr) as number) - (posmap.get(b.tkeystr) as number);
                }
                else {
                    const adeps = this.irasm.getTypeDependencyInfo(a).filter((dep) => !allfdecls.some((fdecl) => fdecl.tkeystr === dep.tkeystr));
                    const bdeps = this.irasm.getTypeDependencyInfo(b).filter((dep) => !allfdecls.some((fdecl) => fdecl.tkeystr === dep.tkeystr));

                    if(adeps.some((dep) => dep.tkeystr === b.tkeystr)) {
                        return 1;
                    }
                    else if(bdeps.some((dep) => dep.tkeystr === a.tkeystr)) {
                        return -1;
                    }
                    else {
                        return (posmap.get(a.tkeystr) as number) - (posmap.get(b.tkeystr) as number);
                    }
                }
            }
        });

        const decltdd = [...allntypes, ...allftypes]
        .filter((ttd) => {
            if(!(ttd instanceof IRNominalTypeSignature)) {
                return true;
            }
            else {
                const ctd = this.irasm.alltypes.get((ttd as IRNominalTypeSignature).tkeystr) as IRAbstractNominalTypeDecl;
                return !((ctd instanceof IRPrimitiveEntityTypeDecl) || (ctd instanceof IREnumTypeDecl) || (ctd instanceof IRTypedeclSimpleTypeDecl) || (ctd instanceof IRTypedeclBoundedTypeDecl) || (ctd instanceof IRTypedeclCStringTypeDecl) || (ctd instanceof IRTypedeclStringTypeDecl));
            }
        })
        .map((ttd) => {
            if(!(ttd instanceof IRNominalTypeSignature)) {
                assert(!(ttd instanceof IRVoidTypeSignature), "Don't think we should ever be doing this...");

                if(ttd instanceof IREListTypeSignature) {
                    return this.emitEListTypeInfo(ttd);
                }
                else if(ttd instanceof IRDashResultTypeSignature) {
                    assert(false, `CPPEmitter: need to implement DashResult type signature emission for key ${ttd.tkeystr}`);
                }
                else if(ttd instanceof IRFormatTypeSignature) {
                    return this.emitFormatTypeInfo(ttd);
                }
                else if(ttd instanceof IRLambdaParameterPackTypeSignature) {
                    return this.emitLambdaParameterPackTypeInfo(ttd);
                }
                else {
                    assert(false, "CPPEmitter: unknown typedeporder (TYPESIG) type decl emission -- " + ttd.tkeystr);
                }    
            }
            else {
                const ctd = this.irasm.alltypes.get(ttd.tkeystr) as IRAbstractNominalTypeDecl;
                if (ctd instanceof IRConstructableTypeDecl) {
                    if (ctd instanceof IRSomeTypeDecl) {
                        return this.emitSomeTypeInfo(ctd);
                    }
                    else if (ctd instanceof IROkTypeDecl) {
                        return this.emitOkTypeInfo(ctd);
                    }
                    else if (ctd instanceof IRFailTypeDecl) {
                        return this.emitFailTypeInfo(ctd);
                    }
                    else if(ctd instanceof IRAPIErrorTypeDecl) {
                        return this.emitIRAPIErrorTypeInfo(ctd);
                    }
                    else if(ctd instanceof IRAPIRejectedTypeDecl) {
                        return this.emitIRAPIRejectedTypeInfo(ctd);
                    }
                    else if(ctd instanceof IRAPIDeniedTypeDecl) {
                        return this.emitIRAPIDeniedTypeInfo(ctd);
                    }
                    else if(ctd instanceof IRAPIDroppedTypeDecl) {
                        return this.emitIRAPIDroppedTypeInfo(ctd);
                    }
                    else if(ctd instanceof IRAPISuccessTypeDecl) {
                        return this.emitIRAPISuccessTypeInfo(ctd);
                    }
                    else if (ctd instanceof IRMapEntryTypeDecl) {
                        return this.emitMapEntryTypeInfo(ctd);
                    }
                    else {
                        assert(false, "CPPEmitter: unknown constructable type decl emission");
                    }
                }
                else if(ctd instanceof IRAbstractCollectionTypeDecl) {
                    if(ctd instanceof IRListTypeDecl) {
                        return this.emitListTypeInfo(ctd);
                    }
                    else if(ctd instanceof IRSetTypeDecl) {
                        return this.emitSetTypeInfo(ctd);
                    }
                    else if(ctd instanceof IRMapTypeDecl) {
                        return this.emitMapTypeInfo(ctd);
                    }
                    else {
                        assert(false, "CPPEmitter: unknown abstract collection type decl emission");
                    }
                }
                else if(ctd instanceof IREntityTypeDecl) {
                    return this.emitStdEntityTypeInfo(ctd);
                }
                else if (ctd instanceof IRInternalConceptTypeDecl) {
                    if (ctd instanceof IROptionTypeDecl) {
                        return this.emitOptionTypeInfo(ctd);
                    }
                    else if (ctd instanceof IRResultTypeDecl) {
                        return this.emitResultTypeInfo(ctd);
                    }
                    else if(ctd instanceof IRAPIResultTypeDecl) {
                        return this.emitAPIResultTypeInfo(ctd);
                    }
                    else {
                        assert(false, "CPPEmitter: unknown primitive concept type decl emission");
                    }
                }
                else if(ctd instanceof IRConceptTypeDecl) {
                    return this.emitConceptTypeInfo(ctd);
                }
                else if(ctd instanceof IRDatatypeMemberEntityTypeDecl) {
                    return this.emitDatatypeMemberEntityTypeDecl(ctd);
                }
                else if(ctd instanceof IRDatatypeTypeDecl) {
                    return this.emitDatatypeTypeDeclInfo(ctd);
                }
                else {
                    assert(false, "CPPEmitter: unknown typedeporder (NOMINAL) type decl emission -- " + ttd.tkeystr);
                }
            }
        });

        const tasks = this.irasm.tasks.map((task) => this.emitIRTaskDeclInfo(task));

        return [
            [pdecls, redecls, ...enumdd.map((tt) => tt[0]), ...gtddd.map((tt) => tt[0]), ...btddd.map((tt) => tt[0]), ...cstringdd.map((tt) => tt[0]), ...stringdd.map((tt) => tt[0]), ...sccfdecls, ...decltdd.map((tt) => tt[0]), ...tasks.map((tt) => tt[0])].join("\n\n"),
            [redefs, ...enumdd.map((tt) => tt[1]), ...gtddd.map((tt) => tt[1]), ...btddd.map((tt) => tt[1]), ...cstringdd.map((tt) => tt[1]), ...stringdd.map((tt) => tt[1]), fcstringdd, fstringdd, ...decltdd.map((tt) => tt[1]), ...tasks.map((tt) => tt[1])].join("\n\n")
        ];
    }

    private emitAllInvokeInfo(): [string, string] {
        const idecls = this.irasm.invokes.filter((invk) => !(invk.body instanceof IRAbstractBody)).map((invk) => this.emitIRInvokeDeclInfo(invk));
        const taskdecls = this.irasm.taskactions.map((task) => this.emitIRTaskActionDeclInfo(task));

        const constdecls = this.irasm.constants.map((c) => this.emitConstantDeclInfo(c));

        return [
            [...idecls.map((idecl) => idecl[0]), ...taskdecls.map((tdecl) => tdecl[0]), ...constdecls.map((cdecl) => cdecl[0])].join("\n\n"),
            [...idecls.map((idecl) => idecl[1]), ...taskdecls.map((tdecl) => tdecl[1]), ...constdecls.map((cdecl) => cdecl[1])].join("\n\n")
        ];
    }

    private generateFieldDefaultImpls(): [string, string] {
        const dfields = [...this.irasm.alltypes].flatMap((tp) => tp[1].fields.filter((ff) => ff.defaultValue !== undefined && !ff.defaultValue.isconst));
        
        const dfielddecls = dfields.map((ff) => {
            const dfname = TransformCPPNameManager.generateNameForFieldDefaultFunction(ff.enclosingType.tkeystr, ff.fname, false);
            
            const encltype = this.irasm.alltypes.get(ff.enclosingType.tkeystr) as IRAbstractNominalTypeDecl;
            const rtype = this.typeInfoManager.emitTypeAsReturn(ff.declaredType.tkeystr);

            const ffargs = encltype.fields.filter((f) => f.defaultValue === undefined || f.defaultValue.isconst).map((f) => {
                const ttype = this.typeInfoManager.emitTypeAsParameter(f.declaredType.tkeystr, false, false);
                return `${ttype} ${TransformCPPNameManager.convertIdentifier("$" + f.fname)}`;
            });

            return `${rtype} ${dfname}(${ffargs.join(", ")});`;
        });

        const dfieldimpls = dfields.map((ff) => {
            const dfname = TransformCPPNameManager.generateNameForFieldDefaultFunction(ff.enclosingType.tkeystr, ff.fname, false);
            
            const dfinfo = ff.defaultValue as { stmts: IRStatement[]; value: IRSimpleExpression; isconst: boolean; };
            const encltype = this.irasm.alltypes.get(ff.enclosingType.tkeystr) as IRAbstractNominalTypeDecl;
            const rtype = this.typeInfoManager.emitTypeAsReturn(ff.declaredType.tkeystr);
            
            const rstmt = `return ${this.emitIRSimpleExpression(dfinfo.value, true)};`;

            const ffargs = encltype.fields.filter((f) => f.defaultValue === undefined || f.defaultValue.isconst).map((f) => {
                const ttype = this.typeInfoManager.emitTypeAsParameter(f.declaredType.tkeystr, false, false);
                return `${ttype} ${TransformCPPNameManager.convertIdentifier("$" + f.fname)}`;
            });

            const stddefault = `${rtype} ${dfname}(${ffargs.join(", ")}) ` +
                `${this.emitStatementList(dfinfo.stmts, [], [rstmt], "")}\n`;

            return stddefault;
        });

        return [dfielddecls.join("\n"), dfieldimpls.join("\n")];
    }

    private generateFieldDefaultParseImpls(): [string, string] {
        const afields = [...this.irasm.alltypes].flatMap((tp) => tp[1].fields);
        const dfields = afields.filter((ff) => ff.defaultValue !== undefined);
        
        const dfielddecls = dfields.map((ff) => {
            const pdfname = TransformCPPNameManager.generateNameForFieldDefaultFunction(ff.enclosingType.tkeystr, ff.fname, true);
            return `void ${pdfname}(const void** args, void* resptr);`;
        });

        const dfieldimpls = dfields.map((ff) => {
            const pdfname = TransformCPPNameManager.generateNameForFieldDefaultFunction(ff.enclosingType.tkeystr, ff.fname, true);

            const dfinfo = ff.defaultValue as { stmts: IRStatement[]; value: IRSimpleExpression; isconst: boolean; };
            const encltype = this.irasm.alltypes.get(ff.enclosingType.tkeystr) as IRAbstractNominalTypeDecl;
            const rtype = this.typeInfoManager.emitTypeAsStd(ff.declaredType.tkeystr);
            
            const rstmt = `*(${rtype}*)resptr = ${this.emitIRSimpleExpression(dfinfo.value, true)};`;

            if(dfinfo.isconst) {
                return `void ${pdfname}(const void** args, void* resptr) { ${this.emitStatementList(dfinfo.stmts, [], [rstmt], "")} }\n`;
            }
            else {
                const sargs = encltype.saturatedBFieldInfo.map((bfi) => {
                     const containingtype = this.irasm.alltypes.get(bfi.containingtype.tkeystr) as IRAbstractNominalTypeDecl;
                     return containingtype.fields.find((f) => f.fkey === bfi.fkey) as IRMemberFieldDecl;
                 });

                //TODO: at some point to ensure that fields are initialized in the correct order based on their dependencies not just linearly

                const ffargs = sargs.map<[IRMemberFieldDecl, number]>((f, ii) => [f, ii]).filter((fp) => fp[0].defaultValue === undefined || fp[0].defaultValue.isconst).map((fp) => {
                    const [f, ii] = fp;
                    const ttype = this.typeInfoManager.emitTypeAsStd(f.declaredType.tkeystr);
                    return `${ttype} ${TransformCPPNameManager.convertIdentifier("$" + f.fname)} = *((${ttype}*)args[${ii}]);`;
                });

                const stddefault = `void ${pdfname}(const void** args, void* resptr) ` +
                    `${this.emitStatementList(dfinfo.stmts, ffargs, [rstmt], "")}\n`;

                return stddefault;
            }
        });

        return [dfielddecls.join("\n"), dfieldimpls.join("\n")];
    }

    private generateVCallImplSingle(vinvk: IRVInvokeInfo): [string, string] {
        const haspassing = vinvk.params.some((p) => p.pkind !== undefined);
        
        const paramstrs = vinvk.params.map((param) => this.emitIRInvokeParameterDecl(param)).join(", ");
        const rettyps = this.typeInfoManager.emitTypeAsReturn(vinvk.resultType.tkeystr);

        const ideclstr = `${rettyps} ${TransformCPPNameManager.convertInvokeKey(vinvk.vcallkey)}(${paramstrs})`;

        const precondinfo = vinvk.isabstract ? vinvk.preconditions.map((ipcs) => this.emitPreconditionCheckFunction(ipcs, vinvk)) : [];
        const postcondinfo = vinvk.isabstract ? vinvk.postconditions.map((ipcs) => this.emitPostconditionCheckFunction(ipcs, vinvk, haspassing)) : [];

        const ppdecls = [...precondinfo, ...postcondinfo].map((ppc) => ppc[0]);
        const ppdefs = [...precondinfo, ...postcondinfo].map((ppc) => ppc[1]);

        const opts = vinvk.vcallimpls.map((vc, ii) => {
            const dopt = (ii === vinvk.vcallimpls.length - 1) ? "default" : `case ${this.typeInfoManager.getTypeInfo(vc.rcvrtype.tkeystr).bsqtypeid}`;
            return `        ${dopt}: { ${vc.impl.map((stmt) => this.emitAtomicStatement(stmt)).join(" ")} }`;
        });
        const bodystr = `\n{\n    switch(${TransformCPPNameManager.convertIdentifier("this")}.uval.typeinfo->bsqtypeid) {\n` +
            opts.join("\n") + "\n" +
        `    }\n}`;
        const idefstr = ideclstr + bodystr;

        return [(ppdecls.length !== 0 ? ppdecls.join("\n") + "\n" : "") + ideclstr + ";", (ppdefs.length !== 0 ? ppdefs.join("\n") + "\n" : "") + idefstr];
    }

    private generateVCallImpls(): [string, string] {
        const vinfos = this.irasm.vcallimpls.map((vc) => this.generateVCallImplSingle(vc));
        const vdecls = vinfos.map((vi) => vi[0]);
        const vdefs = vinfos.map((vi) => vi[1]);

        return [vdecls.join("\n"), vdefs.join("\n")];
    }

    private generateHeaderSetup(): string {
        return [
            '#include <iostream>',
            '#include <fstream>',
            '',
            '#include "./runcpp/common.h"',
            '#include "./runcpp/core/coredecls.h"',
            '#include "./runcpp/core/elist.h"',
            '#include "./runcpp/core/list_t.h"',
            '#include "./runcpp/core/mapentry.h"',
            '#include "./runcpp/core/set_t.h"',
            '#include "./runcpp/core/map_kv.h"',
            '',
            '#include "./runcpp/core/apiresult.h"',
            '',
            '#include "./runcpp/runtime/taskinfo.h"',
            '#include "./runcpp/runtime/hole.h"',
            '',
            '#include "./runcpp/runtime/allocator/gc.h"'
        ].join("\n");
    }

    private isTypeSignatureEmittable(tsig: IRTypeSignature): boolean {
        return !((tsig instanceof IRVoidTypeSignature) || (tsig instanceof IRLambdaParameterPackTypeSignature));
    }

    //Emit the initialization operations needed
    private emitStaticInitializationOps(): string {
        const constlayoutbytes = this.irasm.constants.map((cc) => this.typeInfoManager.getLayoutInfo(cc.declaredType.tkeystr).bytesize).reduce((acc, v) => acc + v, 0);
        const globalbuff = `void* BSQ_g_globaldata[${constlayoutbytes}];\n`;

        const tkeytoidentries = this.irasm.typedeporder.filter((tkey) => this.isTypeSignatureEmittable(tkey)).map((tkey) => {
            const tinfo = this.typeInfoManager.getTypeInfo(tkey.tkeystr);
            return `{ std::string("${tkey.tkeystr}"), ${tinfo.bsqtypeid} }`;
        });

        const infoentries = this.irasm.typedeporder.filter((tkey) => this.isTypeSignatureEmittable(tkey)).map((tkey) => {
            const ctname = TransformCPPNameManager.convertTypeKey(tkey.tkeystr);
            const tinfo = this.typeInfoManager.getTypeInfo(tkey.tkeystr);
            return `{ ${tinfo.bsqtypeid}, &g_typeinfo_${ctname} }`;
        });

        const enuminfoentries = this.irasm.enums.map((e) => {
            const ctname = TransformCPPNameManager.convertTypeKey(e.tkey);
            const tinfo = this.typeInfoManager.getTypeInfo(e.tkey); 
            return `{ ${tinfo.bsqtypeid}, { ${e.members.length}, { (const char**)${ctname}::BSQ_members } } }`; 
        });

        const typeinfomaps = `namespace ᐸRuntimeᐳ {\n` +
        `    std::unordered_map<std::string, uint32_t> TypeInfo::tkeytoidmap = { ${tkeytoidentries.join(", ")} };\n` +
        `    std::unordered_map<uint32_t, const TypeInfo*> TypeInfo::tinfomap = { ${infoentries.join(", ")} };\n` +
        `    std::unordered_map<uint32_t, std::pair<size_t, const char**>> TypeInfo::enuminfomap = { ${enuminfoentries.join(", ")} };\n` +
        '}';

        return [globalbuff, typeinfomaps].join("\n") + "\n";
    }

    ////
    //Emit command line main support
    private emitParseArgsMain(params: IRInvokeParameterDecl[]): string {
        const jsonchecks = 
            '    volatile bool injson = false;\n    volatile bool outjson = false;\n    int scount = 1;\n' +
            '    while(scount < argc) {\n' +
            '        if(std::strcmp(argv[scount], "--injson") == 0) { injson = true; scount++; }\n' +
            '        else if(std::strcmp(argv[scount], "--outjson") == 0) { outjson = true; scount++; }\n' +
            '        else if(std::strcmp(argv[scount], "--json") == 0) { injson = true; outjson = true; scount++; }\n' +
            '        else { break; }\n' +
            '    }\n' +
            '\n';

        if(params.length === 0) {
            return jsonchecks + '    //No args';
        }
        else {
            const argistrs = params.map((p, ii) => {
                const vname = TransformCPPNameManager.convertIdentifier(p.name);
                const typeinfo = this.typeInfoManager.getTypeInfo(p.type.tkeystr);

                const hhparse = 
                `    if(argc <= ${ii} + scount) { printf("Missing argument for parameter ${p.name}\\n"); exit(1); }\n` +
                `    if(std::strcmp(argv[${ii} + scount], "-f") == 0 || std::strcmp(argv[${ii} + scount], "--file") == 0) { fread = true; scount++; }\n` +
                `    else if(std::strcmp(argv[${ii} + scount], "-a") == 0 || std::strcmp(argv[${ii} + scount], "--allfiles") == 0) { freadall = true; scount++; }\n` +
                `    else if(std::strcmp(argv[${ii} + scount], "-c") == 0 || std::strcmp(argv[${ii} + scount], "--cin") == 0) { cinread = true; scount++; }\n` +
                `    else { ; }\n` +
                `    if(argc <= ${ii} + scount) { printf("Missing argument for parameter ${p.name}\\n"); exit(1); }\n` +
                `\n` +
                `    size_t ibytes_${vname} = 0;\n` +
                `    std::list<uint8_t*> iobb_${vname} = { };\n`;

                const initforparse_file = 
                `    if(fread || freadall) {\n` + 
                `        fread = false;\n` +
                `        std::ifstream bsqcontents(argv[${ii} + scount], std::ios::binary | std::ios::in | std::ios::ate);\n` +
                `        if(!bsqcontents.is_open()) { printf("Failed to open file %s\\n", argv[${ii} + scount]); exit(1); }\n` +
                `        ibytes_${vname} = bsqcontents.tellg();\n` +
                `        bsqcontents.seekg(0, std::ios::beg);\n` +
                '\n' +
                `        for(size_t jj = 0; jj < ibytes_${vname}; jj += ᐸRuntimeᐳ::MINT_IO_BUFFER_ALLOCATOR_BLOCK_SIZE) {\n` +
                `            iobb_${vname}.push_back(ᐸRuntimeᐳ::g_alloc_info.io_buffer_alloc());\n` +
                `            size_t jend = std::min(jj + ᐸRuntimeᐳ::MINT_IO_BUFFER_ALLOCATOR_BLOCK_SIZE, ibytes_${vname});\n` +
                `            if(!bsqcontents.read(reinterpret_cast<char*>(iobb_${vname}.back()), jend - jj)) { printf("Failed to read file %s\\n", argv[${ii} + scount]); exit(1); }\n` +
                `        }\n` +
                `        bsqcontents.close();\n` +
                `    }`;

                const initforparse_stdin =
                `    else if(cinread) {\n` +
                `        cinread = false;\n` +
                `        assert(false);\n` +
                `    }`;

                const initforparse_arg = 
                `    else {\n` +
                `        ibytes_${vname} = std::strlen(argv[${ii} + scount]);\n` +
                `        iobb_${vname}.push_back(ᐸRuntimeᐳ::g_alloc_info.io_buffer_alloc());\n` +
                `        std::copy(argv[${ii} + scount], argv[${ii} + scount] + ibytes_${vname}, iobb_${vname}.back());\n` +
                `    }\n`;
            
                const pargs = 
                `    if (setjmp(*ᐸRuntimeᐳ::tl_bosque_info.current_task->error_handler) > 0) {\n` +
                `        auto perr = ᐸRuntimeᐳ::tl_bosque_info.current_task->pending_error.value();\n` +
                `        if(perr.message != nullptr) { printf("Parsing error: %s\\n", perr.message); }\n` +
                `        exit(1);\n` +
                `    }\n\n` +
                `    ${this.typeInfoManager.emitTypeAsStd(p.type.tkeystr)} _${vname}{};\n` +
                '    if(injson) {\n' +
                `        ᐸRuntimeᐳ::TaskInfo::jsonParseIntoBSQ<${this.typeInfoManager.emitTypeAsStd(p.type.tkeystr)}>(iobb_${vname}, ibytes_${vname}, ${typeinfo.bsqtypeid}, _${vname});\n` +
                '    } else {\n' +
                `        ᐸRuntimeᐳ::TaskInfo::bapiParseIntoBSQ<${this.typeInfoManager.emitTypeAsStd(p.type.tkeystr)}>(true, iobb_${vname}, ibytes_${vname}, ${typeinfo.bsqtypeid}, _${vname});\n` +
                '    }\n';
            
                const finalizeparse = 
                `    ᐸRuntimeᐳ::g_alloc_info.io_buffer_free_list(iobb_${vname});\n`;

                return [hhparse, initforparse_file, initforparse_stdin, initforparse_arg, pargs, finalizeparse].join("\n");
            });

            return jsonchecks + '    bool fread = false;\n    bool freadall = false;\n    bool cinread = false;\n\n' + argistrs.join("\n\n");
        }
    }

    private emitEmitResultToStdoutMain(rtype: IRTypeSignature): string {
        const tsig = this.typeInfoManager.getTypeInfo(rtype.tkeystr);

        return '    std::list<uint8_t*> oibb; size_t obytes = 0;\n' +
            '    if(outjson) {\n' +
            `        obytes = ᐸRuntimeᐳ::tl_bosque_info.current_task->bsqEmitIntoJSON<${this.typeInfoManager.emitTypeAsStd(rtype.tkeystr)}>(true, ${tsig.bsqtypeid}, result, oibb);\n` +
            '    }\n' +
            '    else {\n' +
            `        obytes = ᐸRuntimeᐳ::tl_bosque_info.current_task->bsqEmitIntoBAPI<${this.typeInfoManager.emitTypeAsStd(rtype.tkeystr)}>(true, ${tsig.bsqtypeid}, result, oibb);\n` +
            '    }\n\n' +
            '    //TODO assume chars are all printable for now\n' +
            '    size_t ii = 0; auto biter = oibb.begin();\n' +
            '    while(biter != oibb.end()) {\n' +
            '        for(size_t jj = 0; jj < std::min(ᐸRuntimeᐳ::MINT_IO_BUFFER_ALLOCATOR_BLOCK_SIZE, obytes - ii); ++jj) {\n' +
            '            printf("%c", reinterpret_cast<const char*>(*biter)[jj]);\n' +
            '        }\n' +
            '        ii += std::min(ᐸRuntimeᐳ::MINT_IO_BUFFER_ALLOCATOR_BLOCK_SIZE, obytes - ii);\n' +
            '        biter++;\n' +
            '    }\n' +
            '    printf("\\n");\n\n' +
            '    ᐸRuntimeᐳ::g_alloc_info.io_buffer_free_list(oibb);\n';
    }

    private emitMainPreConditionChecks(ikey: string, args: string[], preconds: IRPreConditionDecl[]): string {
        if(preconds.length === 0) {
            return "";
        }

        let prehandler = '    if (setjmp(*ᐸRuntimeᐳ::tl_bosque_info.current_task->error_handler) > 0) {\n' +
            '        auto perr = ᐸRuntimeᐳ::tl_bosque_info.current_task->pending_error.value();\n' +
            '        auto pfile = std::string(perr.file);\n' +
            '        auto pbfile = std::string(pfile.cbegin() + pfile.find_last_of("/") + 1, pfile.cend());\n' +
            '        printf("Main precondition failed on line %d in file %s\\n", perr.line, pbfile.c_str());\n' +
            '        if(perr.message != nullptr) { printf("  with message: %s\\n", perr.message); }\n' +
            '        exit(1);\n' +
            '    }\n';

        let prechecks = preconds.map((pre, ii) => {
            const prechk = `${TransformCPPNameManager.generateNameForInvokePreconditionCheck(ikey, ii)}(${args.join(", ")})`
            const dtag = pre.diagnosticTag !== undefined ? `"${pre.diagnosticTag}"` : "nullptr";
            return `    ᐸRuntimeᐳ::bsq_requires((bool)(${prechk}), "${pre.file}", ${pre.sinfo.line}, ${dtag}, "Failed Requires");`;
        });

        return prehandler + prechecks.join("\n") + "\n";
    }

    private emitMainPostConditionChecks(ikey: string, args: string[], res: string, postconds: IRPostConditionDecl[]): string {
        if(postconds.length === 0) {
            return "";
        }

        let posthandler = '    if (setjmp(*ᐸRuntimeᐳ::tl_bosque_info.current_task->error_handler) > 0) {\n' +
            '        auto perr = ᐸRuntimeᐳ::tl_bosque_info.current_task->pending_error.value();\n' +
            '        auto pfile = std::string(perr.file);\n' +
            '        auto pbfile = std::string(pfile.cbegin() + pfile.find_last_of("/") + 1, pfile.cend());\n' +
            '        printf("Main postcondition failed on line %d in file %s\\n", perr.line, pbfile.c_str());\n' +
            '        if(perr.message != nullptr) { printf("  with message: %s\\n", perr.message); }\n' +
            '        exit(1);\n' +
            '    }\n';

        let postchecks = postconds.map((post, ii) => {
            const postchk = `${TransformCPPNameManager.generateNameForInvokePostconditionCheck(ikey, ii)}(${[res, ...args].join(", ")})`
            const dtag = post.diagnosticTag !== undefined ? `"${post.diagnosticTag}"` : "nullptr";
            return `    ᐸRuntimeᐳ::bsq_ensures((bool)(${postchk}), "${post.file}", ${post.sinfo.line}, ${dtag}, "Failed Ensures");`;
        });

        return posthandler + postchecks.join("\n") + "\n";
    }

    private emitFMain(idecl: IRInvokeDecl): string {
        const parse = this.emitParseArgsMain(idecl.params);

        const invokeargs = idecl.params.map((p) => "_" + TransformCPPNameManager.convertIdentifier(p.name));

        const preconds = this.emitMainPreConditionChecks(idecl.ikey, invokeargs, idecl.preconditions);
        const invoke = '    if (setjmp(*ᐸRuntimeᐳ::tl_bosque_info.current_task->error_handler) > 0) {\n' +
            '        auto perr = ᐸRuntimeᐳ::tl_bosque_info.current_task->pending_error.value();\n' +
            '        auto pfile = std::string(perr.file);\n' +
            '        auto pbfile = std::string(pfile.cbegin() + pfile.find_last_of("/") + 1, pfile.cend());\n' +
            '        printf("Error on line %d in file %s\\n", perr.line, pbfile.c_str());\n' +
            '        if(perr.message != nullptr) { printf("  with message: %s\\n", perr.message); }\n' +
            '        exit(1);\n' +
            '    }\n\n' +
            `    auto result = ${TransformCPPNameManager.convertInvokeKey(idecl.ikey)}(${invokeargs.join(", ")});\n`;

        const postconds = this.emitMainPostConditionChecks(idecl.ikey, invokeargs, "result", idecl.postconditions);
        const print = this.emitEmitResultToStdoutMain(idecl.resultType);

        return `void mmain(int argc, char** argv)\n` +
        `{\n` +
        parse + "\n" +
        preconds + "\n" +
        invoke + "\n" +
        postconds + "\n" +
        print + "\n" +
        `}`;
    }

    private emitTMain(tdecl: IRTaskDecl): string {
        const idecl = this.irasm.taskactions.find((v) => v.ikey === `${tdecl.tkey}@start`) as IRTaskActionDecl;
        const parse = this.emitParseArgsMain([...idecl.params.slice(1), ...tdecl.fields.map((bf) => new IRInvokeParameterDecl(bf.fname, bf.declaredType, undefined, undefined, undefined))]);

        const envs = tdecl.envreqs.map((ev) => `"${ev.evname}"`);
        const loadenv = `    ᐸRuntimeᐳ::tl_bosque_info.current_task->loadEnvVars({${envs.join(", ")}});`;

        const consargs = tdecl.fields.map((bf) => "_" + TransformCPPNameManager.convertIdentifier(bf.fname));
        const initialize = `    auto _self = ${this.typeInfoManager.emitTypeAsStd(tdecl.tkey)}{${consargs.join(", ")}};\n` +
            ((idecl.postconditions.length !== 0) ? `    auto __self = _self;\n` : "") +
            `    // Initialize task runtimes here if needed\n`;

        const invokeargs = idecl.params.map((p) => "_" + TransformCPPNameManager.convertIdentifier(p.name));
        
        //
        //TODO: how does this work with self? Is that a parameter or do we pass the args individually? Or one for preconditions and one for postconditions?
        //

        //
        //TODO: we are also not handling the $events parameter here
        //

        const preconds = this.emitMainPreConditionChecks(idecl.ikey, invokeargs, idecl.preconditions);
        const invoke = '    if (setjmp(*ᐸRuntimeᐳ::tl_bosque_info.current_task->error_handler) > 0) {\n' +
            '        auto perr = ᐸRuntimeᐳ::tl_bosque_info.current_task->pending_error.value();\n' +
            '        auto pfile = std::string(perr.file);\n' +
            '        auto pbfile = std::string(pfile.cbegin() + pfile.find_last_of("/") + 1, pfile.cend());\n' +
            '        printf("Error on line %d in file %s\\n", perr.line, pbfile.c_str());\n' +
            '        if(perr.message != nullptr) { printf("  with message: %s\\n", perr.message); }\n' +
            '        exit(1);\n' +
            '    }\n\n' +
            `    auto result = ${TransformCPPNameManager.convertInvokeKey(idecl.ikey)}(${invokeargs.join(", ")});\n`;

        const postconds = this.emitMainPostConditionChecks(idecl.ikey, ["__self", ...invokeargs], "result", idecl.postconditions);
        const print = this.emitEmitResultToStdoutMain(idecl.resultType);

        return `void mmain(int argc, char** argv)\n` +
        `{\n` +
        parse + "\n" +
        loadenv + "\n" +
        initialize + "\n" +
        preconds + "\n" +
        invoke + "\n" +
        postconds + "\n" +
        print + "\n" +
        `}`;
    }

    private emitCommandLineMain(ns: string): string | undefined {
        const idecl = this.irasm.invokes.find((v) => v.ikey === `${ns}::main`);
        const tdecl = this.irasm.tasks.find((v) => v.tkey === `${ns}::Main`);
        if(idecl === undefined && tdecl === undefined) {
            return undefined;
        }
        
        const mmain = (idecl !== undefined) ? this.emitFMain(idecl) : this.emitTMain(tdecl as IRTaskDecl);

        const sallocs = [
            ...(this.irasm.primitives.map((pdcl) => this.typeInfoManager.generateAllocatorNameForTypeKeySpecialMapEntry(pdcl.tkey)).filter((aa) => aa !== undefined) as string[][]),
            ...(this.irasm.collections.map((cdcl) => this.typeInfoManager.generateAllocatorNameForTypeKeySpecialMapEntry(cdcl.tkey)).filter((aa) => aa !== undefined) as string[][]),
            ...(this.irasm.eventlists.map((ccdl) => this.typeInfoManager.generateAllocatorNameForTypeKeySpecialMapEntry(ccdl.tkey)).filter((aa) => aa !== undefined) as string[][]),
        ].flat();

        const allocs = [
            ...(this.irasm.entities.map((edcl) => this.typeInfoManager.generateAllocatorNameForTypeKeyGeneralMapEntry(edcl.tkey)).filter((aa) => aa !== undefined) as string[]),
            ...(this.irasm.datamembers.map((cdcl) => this.typeInfoManager.generateAllocatorNameForTypeKeyGeneralMapEntry(cdcl.tkey)).filter((aa) => aa !== undefined) as string[])
        ];

        const initializegc = '{\n' +
        '        //always thread safe on this initialization phase since we have not started any other threads yet\n' +
        '        void** rbp = (void**)__builtin_frame_address(0);\n' +
        `        ᐸRuntimeᐳ::tl_alloc_info.initialize(rbp, ᐸRuntimeᐳ::processPendingDeleteWork, ᐸRuntimeᐳ::collect, {${[...sallocs, ...allocs].join(', ')}});\n` +
        '    }\n';

        const notes = "//TODO ---- need to dispatch on things and handle useage + agents.md";

        return mmain + "\n\n" +
               'int main(int argc, char** argv) {\n' +
               '    ᐸRuntimeᐳ::TaskInfo maintask(ᐸRuntimeᐳ::TaskInfo::generateFreshTaskId(), nullptr, ᐸRuntimeᐳ::TaskPriority::pimmediate(), nullptr, {});\n' +
               '    ᐸRuntimeᐳ::tl_bosque_info.current_task = &maintask;\n\n' +
               '    ᐸRuntimeᐳ::g_alloc_info.initializeGlobalRegion(BSQ_g_globaldata);\n' +
               `    ${initializegc}\n` +
               `    ${notes}\n` +
               `    std::jmp_buf rootjmp; ᐸRuntimeᐳ::tl_bosque_info.current_task->error_handler = &rootjmp;\n` +
               `    mmain(argc, argv);\n` +
               '\n' +
               `    ᐸRuntimeᐳ::tl_alloc_info.cleanup();\n` +
               `    return 0;\n` +
               '}\n';
    }

    emitInvokeForKey(ikey: string): string {
        const invk = this.irasm.invokes.find((v) => v.ikey === ikey);

        return this.emitIRInvokeDeclInfo(invk as IRInvokeDecl)[1];
    }

    emitIRStartActionDeclInfo(ikey: string): string {
        const action = this.irasm.taskactions.find((v) => v.ikey === ikey);

        return this.emitIRTaskActionDeclInfo(action as IRInvokeDecl)[1];
    }

    public emitForCommandLine(ns: string): [string, string] | undefined {
        const typeinfo = this.emitTypeDeclInfo();
        const fdefparseimpls = this.generateFieldDefaultParseImpls();
        const fdefimpls = this.generateFieldDefaultImpls();
        const vimpls = this.generateVCallImpls();
        const iinfo = this.emitAllInvokeInfo();

        const headerstrs = [
            this.generateHeaderSetup(), '',
            fdefparseimpls[0], '',
            typeinfo[0], '',
            vimpls[0], '',
            fdefimpls[0], '',
            iinfo[0],
        ].join("\n");

        const statisinitstr = this.emitStaticInitializationOps();
        const mainstr = this.emitCommandLineMain(ns);
        if(mainstr === undefined) {
            return undefined;
        }

        const implstrs = [
            '#include "./app.h"', '',
            fdefparseimpls[1], '',
            typeinfo[1], '',
            iinfo[1], '',
            vimpls[1], '',
            fdefimpls[1], '',
            statisinitstr, '',
            mainstr
        ].filter((s) => s.length !== 0).join("\n");

        return [headerstrs, implstrs];
    }

    static createEmitter(irasm: IRAssembly): CPPEmitter {
        const tmgr = TypeInfoManager.generateTypeInfos(irasm);
        const ee = new CPPEmitter(irasm, tmgr);

        return ee;
    }
}

export {
    CPPEmitter
};
