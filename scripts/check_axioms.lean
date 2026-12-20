module

public import Lean
public import ColoringChannels

/-!
Fail-closed `.olean` isolation, axiom/computability, extended compiler-override
and meta/IO/partial source guard, and specification-lock audit for `ColoringChannels`
(Lean 4.36.0 + Mathlib4 v4.36.0).

0. **Tier 0 — `ColoringChannels.Statement` `.olean` isolation check:**
   imports `ColoringChannels.Statement` independently via `Lean.importModules`
   (`trustLevel := 0, loadExts := false`) and asserts:
   (a) every direct import begins with `Init`, `Std`, or `Mathlib`, and the transitive
       `header.moduleNames` contains zero other `ColoringChannels.*` modules;
   (b) zero non-internal user `ConstantInfo.thmInfo` and zero `ConstantInfo.axiomInfo`
       among `ColoringChannels.Statement`'s own `modData.constNames` (filtering Lean 4
       compiler-auxiliary lemmas via `isCompilerAuxName`).
1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between the proved master & headline specification theorems in `ColoringChannels/Master.lean`
   and all eight top-level `: Prop` specifications in `ColoringChannels/Statement.lean`.
2. **Tier 1a — Computable specification & `Poly9` definitions (`!isNoncomputable && !isUnsafe`,
   standard `{propext, Classical.choice, Quot.sound}`):**
   all `22` exported computable definitions in `ColoringChannels/Statement.lean` plus
   `5` computable `Poly9` scaling/multiplication/remainder definitions in
   `ColoringChannels/T4Regime2Data.lean` (`27` total).
3. **Tier 1b — Strictly choice-free pure-`Init` computable kernel-certificate definitions
   (`!isNoncomputable && !isUnsafe`, `[propext, Quot.sound]`):**
   `7` pure-`Init` `Poly9` evaluator & checker definitions in
   `ColoringChannels/T4Regime2Data.lean` (zero `Classical.choice`).
4. **Tier 1c — Noncomputable real/supremum/trigonometric/log/pow specification definitions
   (`!isUnsafe`, standard `{propext, Classical.choice, Quot.sound}`):**
   all `32` exported `noncomputable def`s in `ColoringChannels/Statement.lean`.
5. **Tier 2 — Principal theorems (`!isUnsafe`, `{propext, Classical.choice, Quot.sound}`):**
   `78` headline and principal theorems spanning all `9` proof modules (`Foundation`,
   `T4Regime1`, `T4Regime2Data`, `T4Regime2Cert`, `ColoringTelescoping`, `KappaBounds`,
   `UniformPaths`, `LocalOptAndBlocks`, and `Master`).
6. **Tier 3 — Fail-closed compiler-override, `unsafe`, and extended meta/IO/partial source guard:**
   scans `ColoringChannels.lean`, all `10` `.lean` files in `ColoringChannels/`, and
   `scripts/specification_checks.lean` (`12` non-exempt files total) after stripping nested
   block/line comments, string literals, raw strings, and char literals (keeping `«...»`
   guillemets atomic), failing closed if any `unsafe`, `implemented_by`, `csimp`, attribute
   `implemented_by`/`extern`/`csimp`, or extended forbidden token (`partial`, `initialize`,
   `builtin_initialize`, `run_cmd`, `IO.`, `Lean.Elab`, `opaque`, `macro`, `macro_rules`,
   `syntax`) appears.
-/

section StatementLocks

example : ColoringChannels.FoundationSpec_Prop :=
  ColoringChannels.coloringChannels_foundationSpec

example : ColoringChannels.MainTheorem1_Prop :=
  ColoringChannels.coloringChannels_mainTheorem1

example : ColoringChannels.MainTheorem2A_Prop :=
  ColoringChannels.coloringChannels_mainTheorem2A

example : ColoringChannels.MainTheorem2B_Prop :=
  ColoringChannels.coloringChannels_mainTheorem2B

example : ColoringChannels.MainTheorem2C_Prop :=
  ColoringChannels.coloringChannels_mainTheorem2C

example : ColoringChannels.MainTheorem3_Prop :=
  ColoringChannels.coloringChannels_mainTheorem3

example : ColoringChannels.MainTheorem4A_Prop :=
  ColoringChannels.coloringChannels_mainTheorem4A

example : ColoringChannels.MainTheorem4B_Prop :=
  ColoringChannels.coloringChannels_mainTheorem4B

example :
    ColoringChannels.FoundationSpec_Prop ∧
    ColoringChannels.MainTheorem1_Prop ∧
    ColoringChannels.MainTheorem2A_Prop ∧
    ColoringChannels.MainTheorem2B_Prop ∧
    ColoringChannels.MainTheorem2C_Prop ∧
    ColoringChannels.MainTheorem3_Prop ∧
    ColoringChannels.MainTheorem4A_Prop ∧
    ColoringChannels.MainTheorem4B_Prop :=
  ColoringChannels.coloringChannels_all_main_specs

end StatementLocks

namespace AuditHelpers

meta section

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Compiler-auxiliary name classifier (recursive component & `.isInternalDetail` check). -/
def hasInternalComponent : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | n@(.str p _) => n.isInternalDetail || hasInternalComponent p

def isCompilerAuxName (declName : Lean.Name) : Bool :=
  if Lean.isPrivateName declName then
    match Lean.privateToUserName? declName with
    | some u => hasInternalComponent u
    | none => true
  else
    hasInternalComponent declName

def isAllowedStmtImport (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Mathlib" || s.startsWith "Mathlib."

def isOwnPkgModule (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "ColoringChannels" || s.startsWith "ColoringChannels."

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

def containsDottedPrefix (s : String) (lhs : String) (rhs? : Option String := none) : Bool := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut i : Nat := 0
  while i < n do
    if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      let tok := String.ofList buf.toList
      if tok == lhs && j < n && cs[j]! == '.' then
        match rhs? with
        | none => return true
        | some want =>
          let mut k := j + 1
          let mut buf2 : Array Char := #[]
          while k < n && isIdentChar cs[k]! do
            buf2 := buf2.push cs[k]!
            k := k + 1
          if String.ofList buf2.toList == want then
            return true
      i := j
    else
      i := i + 1
  return false

def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

def resolveByUserName (env : Lean.Environment) (target : Lean.Name) :
    Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then .ok hits[0]!
    else if hits.isEmpty then .error s!"missing declaration: {target}"
    else .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Statement.lean .olean isolation check (trustLevel := 0, loadExts := false)
  IO.println "=== Tier 0: ColoringChannels.Statement .olean Isolation Check ==="
  let stmtMod : Name := `ColoringChannels.Statement
  Lean.initSearchPath (← Lean.findSysroot)
  let stmtEnv ← Lean.importModules #[{ module := stmtMod }] {} (trustLevel := 0) (loadExts := false)
  let mut stmtDirectCount : Nat := 0
  let mut stmtTransCount : Nat := 0
  let mut stmtUserThmCount : Nat := 0
  let mut stmtIntThmCount : Nat := 0
  let mut stmtNonIntCount : Nat := 0
  let mut stmtTotalCount : Nat := 0
  match stmtEnv.getModuleIdx? stmtMod with
  | none => violations := violations.push s!"[Tier 0] module {stmtMod} missing after importModules"
  | some mIdx =>
    let modData := stmtEnv.header.moduleData[mIdx.toNat]!
    stmtDirectCount := modData.imports.size
    for imp in modData.imports do
      if !AuditHelpers.isAllowedStmtImport imp.module then
        violations := violations.push s!"[Tier 0] disallowed direct import in {stmtMod}: {imp.module}"
    for m in stmtEnv.header.moduleNames do
      if m != stmtMod then
        stmtTransCount := stmtTransCount + 1
        if AuditHelpers.isOwnPkgModule m then
          violations := violations.push s!"[Tier 0] transitive own-package import in {stmtMod}: {m}"
    let privStmtEnv := stmtEnv.setExporting false
    for cName in modData.constNames do
      let some cInfo := privStmtEnv.find? cName | continue
      stmtTotalCount := stmtTotalCount + 1
      let isAux := AuditHelpers.isCompilerAuxName cName
      if !isAux then stmtNonIntCount := stmtNonIntCount + 1
      match cInfo with
      | .thmInfo _ =>
        if isAux then stmtIntThmCount := stmtIntThmCount + 1
        else
          stmtUserThmCount := stmtUserThmCount + 1
          violations := violations.push s!"[Tier 0] non-internal theorem in {stmtMod}: {cName}"
      | .axiomInfo _ =>
        violations := violations.push s!"[Tier 0] custom axiom in {stmtMod}: {cName}"
      | _ => pure ()
    if stmtUserThmCount == 0 then
      IO.println s!"  [OK-T0] {stmtMod}: directImports={stmtDirectCount} (all Init/Std/Mathlib), transitiveOtherMods={stmtTransCount} (0 own-pkg), userThms=0, internalAuxThms={stmtIntThmCount}, nonIntDecls={stmtNonIntCount}, totalDecls={stmtTotalCount}"

  let allowedStd : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let allowedChoiceFree : List Name := [``propext, ``Quot.sound]

  -- Tier 1a: Computable Statement.lean defs (standard 3 axioms, !isNoncomputable && !isUnsafe)
  let tier1aTargets : List Name := [
    `ColoringChannels.ColoringProfile.Valid,
    `ColoringChannels.isIndepInCov,
    `ColoringChannels.WeightProfile.Valid,
    `ColoringChannels.RealWeightProfile.Valid,
    `ColoringChannels.IsPairwiseDisjoint,
    `ColoringChannels.nonemptySubsets,
    `ColoringChannels.nonSunSigs,
    `ColoringChannels.sunflowerPoly,
    `ColoringChannels.XSun,
    `ColoringChannels.isUniformSunflowerProfile,
    `ColoringChannels.isUniformSunflowerWeight,
    `ColoringChannels.pathPoly,
    `ColoringChannels.cyclePoly,
    `ColoringChannels.uniformPathPoly,
    `ColoringChannels.FoundationSpec_Prop,
    `ColoringChannels.MainTheorem1_Prop,
    `ColoringChannels.MainTheorem2A_Prop,
    `ColoringChannels.MainTheorem2B_Prop,
    `ColoringChannels.MainTheorem2C_Prop,
    `ColoringChannels.MainTheorem3_Prop,
    `ColoringChannels.MainTheorem4A_Prop,
    `ColoringChannels.MainTheorem4B_Prop,
    `ColoringChannels.Regime2Data.scalePoly,
    `ColoringChannels.Regime2Data.mulPoly,
    `ColoringChannels.Regime2Data.scaleP9,
    `ColoringChannels.Regime2Data.mulSP9,
    `ColoringChannels.Regime2Data.remP9
  ]
  IO.println "=== Tier 1a: Computable Specification Defs (standard 3 axioms, computable=true, unsafe=false) ==="
  for userNm in tier1aTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1a] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1a] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1a] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1a] {userNm} disallowed axioms: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1a] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 1b: Choice-free pure-Init computable Poly9 certificate defs ([propext, Quot.sound], computable=true, unsafe=false)
  let tier1bChoiceFreeTargets : List Name := [
    `ColoringChannels.Regime2Data.sumDigits5,
    `ColoringChannels.Regime2Data.mergeAdd,
    `ColoringChannels.Regime2Data.redMerge,
    `ColoringChannels.Regime2Data.addP9,
    `ColoringChannels.Regime2Data.marginP9,
    `ColoringChannels.Regime2Data.checkBoundedPoly,
    `ColoringChannels.Regime2Data.checkL1Nonneg
  ]
  IO.println "=== Tier 1b: Strictly Choice-Free Pure-Init Computable Kernel-Cert Defs ([propext, Quot.sound], computable=true, unsafe=false) ==="
  for userNm in tier1bChoiceFreeTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1b] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedChoiceFree.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1b] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1b] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1b] {userNm} disallowed choice/axiom: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1b] {userNm} : {axioms.toList} (computable=true, choiceFree=true, unsafe=false)"

  -- Tier 1c: Noncomputable Statement.lean defs (standard 3 axioms, unsafe=false)
  let tier1cNoncompTargets : List Name := [
    `ColoringChannels.indepPoly,
    `ColoringChannels.symbolSig,
    `ColoringChannels.sigWeightNat,
    `ColoringChannels.sigWeightReal,
    `ColoringChannels.disjointFamiliesOn,
    `ColoringChannels.disjointFamilies,
    `ColoringChannels.sigPolyOn,
    `ColoringChannels.sigPoly,
    `ColoringChannels.disjointPartition,
    `ColoringChannels.smallestPosRoot,
    `ColoringChannels.growthRate,
    `ColoringChannels.profileGrowthRate,
    `ColoringChannels.weightGrowthRate,
    `ColoringChannels.realWeightGrowthRate,
    `ColoringChannels.thetaSun,
    `ColoringChannels.ThetaSun,
    `ColoringChannels.ThetaMax,
    `ColoringChannels.sunU,
    `ColoringChannels.xSunReal,
    `ColoringChannels.ThetaSunReal,
    `ColoringChannels.zetaStarReal,
    `ColoringChannels.zetaInt,
    `ColoringChannels.realSunWeight,
    `ColoringChannels.bSun,
    `ColoringChannels.F_b,
    `ColoringChannels.M_b,
    `ColoringChannels.thetaPath,
    `ColoringChannels.thetaCycle,
    `ColoringChannels.thetaUniformPath,
    `ColoringChannels.unipSpectralVal,
    `ColoringChannels.unipSecularR,
    `ColoringChannels.unipSecularEq
  ]
  IO.println "=== Tier 1c: Noncomputable Real/Supremum/Trig/Log/Pow Spec Defs (standard 3 axioms, unsafe=false) ==="
  for userNm in tier1cNoncompTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1c] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 1c] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1c] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1c] {userNm} : {axioms.toList} (unsafe=false)"

  -- Tier 2: Headline & principal theorems across all 9 proof modules
  let tier2Targets : List Name := [
    -- Master (11)
    `ColoringChannels.coloringChannels_foundationSpec,
    `ColoringChannels.coloringChannels_mainTheorem1,
    `ColoringChannels.coloringChannels_mainTheorem2A,
    `ColoringChannels.coloringChannels_mainTheorem2B,
    `ColoringChannels.coloringChannels_mainTheorem2C,
    `ColoringChannels.coloringChannels_mainTheorem3,
    `ColoringChannels.coloringChannels_mainTheorem4A,
    `ColoringChannels.coloringChannels_mainTheorem4B,
    `ColoringChannels.coloringChannels_nvSuite,
    `ColoringChannels.coloringChannels_all_main_specs,
    `ColoringChannels.coloringChannels_universal_resolution,
    -- Foundation (16)
    `ColoringChannels.ColoringProfile.toWeightProfile_valid,
    `ColoringChannels.WeightProfile.toReal_valid,
    `ColoringChannels.lemma_V_3_indepPoly_eq_sigPoly,
    `ColoringChannels.lemma_VII_5_disjointPartition,
    `ColoringChannels.sigPoly_eq_prod_mul_disjointPartition,
    `ColoringChannels.sigPolyOn_div_erase,
    `ColoringChannels.sigPolyOn_shearer_mono,
    `ColoringChannels.smallestPosRoot_spec,
    `ColoringChannels.realWeightProfile_root_spec,
    `ColoringChannels.sunU_spec,
    `ColoringChannels.ThetaSunReal_spec,
    `ColoringChannels.lemma_VII_4_real,
    `ColoringChannels.ThetaSun_spec,
    `ColoringChannels.lemma_VII_4_int,
    `ColoringChannels.lemma_D_1_zetaStarReal_lt,
    `ColoringChannels.lemma_D_2_F_b_le_M_b,
    `ColoringChannels.foundationSpec,
    -- T4Regime1 (10)
    `ColoringChannels.disjointPartition_t4,
    `ColoringChannels.sigPoly_t4_eq_prod_Z4,
    `ColoringChannels.sigPoly_t4_expand,
    `ColoringChannels.zetaInt_t4_lt_267_500,
    `ColoringChannels.edge_price_le_inv_four_sub,
    `ColoringChannels.edge_price_le_125_233,
    `ColoringChannels.t4_pos_of_Z4_pos,
    `ColoringChannels.t4_regime1_strict,
    `ColoringChannels.allLe_true_iff,
    `ColoringChannels.t4_c2_complete,
    -- T4Regime2Data (5)
    `ColoringChannels.Regime2Data.formPoly_bounded_check,
    `ColoringChannels.Regime2Data.sosWTreeList_bounded_check,
    `ColoringChannels.Regime2Data.sosWTreeList_eq_check,
    `ColoringChannels.Regime2Data.handelmanData_nonneg_check,
    `ColoringChannels.Regime2Data.remP9_margin_pos_check,
    -- T4Regime2Cert (14)
    `ColoringChannels.evalPoly_mergeAdd,
    `ColoringChannels.evalPoly_redMerge,
    `ColoringChannels.evalPoly_mulPoly,
    `ColoringChannels.evalP9_addP9,
    `ColoringChannels.evalP9_ofSPoly,
    `ColoringChannels.evalP9_mulSP9,
    `ColoringChannels.evalP9_ge_margin,
    `ColoringChannels.lbFreeExpr_pos_on_regime2,
    `ColoringChannels.P4_eq_lbFree_add_squares,
    `ColoringChannels.t4_regime2_wlog0_strict,
    `ColoringChannels.permuteWeight_valid,
    `ColoringChannels.weightGrowthRate_permute,
    `ColoringChannels.t4_c_ge3_complete,
    `ColoringChannels.mainTheorem1,
    -- ColoringTelescoping (7)
    `ColoringChannels.partQ_coloring_telescoping,
    `ColoringChannels.mainTheorem2A,
    `ColoringChannels.t_mul_zetaInt_lt_small_c,
    `ColoringChannels.t_mul_zetaInt_le_three_halves_one_add_log,
    `ColoringChannels.t_mul_zetaInt_le_three_halves_log,
    `ColoringChannels.t_mul_zetaInt_c2_le_two_log,
    `ColoringChannels.mainTheorem2B,
    -- KappaBounds (5)
    `ColoringChannels.M_b_mono_zeta,
    `ColoringChannels.realWeightGrowthRate_le_kappa_of_zeta_bound,
    `ColoringChannels.ThetaMax_le_kappa_of_zetaInt_bound,
    `ColoringChannels.bSun_mul_zetaInt_gt_one_imp_M_b_lt_one,
    `ColoringChannels.mainTheorem2C,
    -- UniformPaths (1)
    `ColoringChannels.mainTheorem3,
    -- LocalOptAndBlocks (8)
    `ColoringChannels.nat_pow_lt_swap,
    `ColoringChannels.mainTheorem4A,
    `ColoringChannels.mainTheorem4B,
    `ColoringChannels.nv1_t4_c11_open,
    `ColoringChannels.nv2_telescoping_and_c3_tail,
    `ColoringChannels.nv3_uniform_path_witnesses,
    `ColoringChannels.nv4_local_opt_witness,
    `ColoringChannels.nv5_blocks_strict_witness
  ]
  IO.println "=== Tier 2: Principal Theorems Across All 9 Proof Modules (standard 3 axioms, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 2] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override, unsafe, and extended meta/IO/partial source guard
  IO.println "=== Tier 3: Exported .lean Compiler-Override, Unsafe & Extended Meta/IO/Partial Source Guard ==="
  let pkgDir : System.FilePath := "ColoringChannels"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["ColoringChannels.lean", "scripts/specification_checks.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 12 then
    violations := violations.push
      s!"[Tier 3] expected exactly 12 non-exempt .lean files (10 modules + barrel + specification_checks), found {leanFiles.size}"
  let forbiddenIdents : List String := [
    "unsafe", "implemented_by", "csimp",
    "partial", "initialize", "builtin_initialize", "run_cmd",
    "opaque", "macro", "macro_rules", "syntax"
  ]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    if AuditHelpers.containsDottedPrefix stripped "IO" none then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `IO.`"
    if AuditHelpers.containsDottedPrefix stripped "Lean" (some "Elab") then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `Lean.Elab`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe/implemented_by/extern/csimp/partial/initialize/run_cmd/IO./Lean.Elab/opaque/macro/syntax)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 (Statement.olean isolated: {stmtDirectCount} Init/Std/Mathlib direct imports, 0 own-pkg transitive, 0 user thms, {stmtIntThmCount} compiler-aux thms, {stmtNonIntCount}/{stmtTotalCount} decls), Tier 1a ({tier1aTargets.length} computable spec defs, std axioms), Tier 1b ({tier1bChoiceFreeTargets.length} strictly choice-free pure-Init Poly9 defs, [propext, Quot.sound]), Tier 1c ({tier1cNoncompTargets.length} noncomputable spec defs, std axioms), Tier 2 ({tier2Targets.length} principal theorems across 9 proof modules), Tier 3 ({leanFiles.size} non-exempt .lean files clean)."
