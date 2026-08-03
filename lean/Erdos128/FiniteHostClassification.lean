import Erdos128.GraphRational

set_option linter.style.header false

/-!
# Checked orbit classification of small finite graphs

The flag certificates only need graphs on six or eight labelled vertices.
Enumerating all `2^28` eight-vertex masks in the kernel would be wasteful.
Instead, this module supplies a generic inductive checker: remove the last
vertex, classify the parent, and record the new vertex's adjacency profile.
For a triangle-free graph that profile is an independent set of the parent.

Generated data need only give, for every representative parent and every
independent profile, a representative child and a relabelling witness.  The
data are untrusted: `ExtensionCertificate.Valid` checks every entry from the
Boolean adjacency masks, and `covers_succ` turns a successful check into the
mathematical exhaustive-classification theorem used by the certificates.
-/

namespace Erdos128.FiniteHostClassification

open scoped BigOperators

/-- A finite Boolean adjacency matrix. -/
abbrev AdjMask (n : ℕ) := Fin n → Fin n → Bool

/-- Looplessness and symmetry of a Boolean adjacency matrix. -/
def IsSimpleMask {n : ℕ} (mask : AdjMask n) : Prop :=
  (∀ i, mask i i = false) ∧ ∀ i j, mask i j = mask j i

/-- Triangle-freeness in a form executable on a finite Boolean mask. -/
def IsTriangleFreeMask {n : ℕ} (mask : AdjMask n) : Prop :=
  ∀ i j k,
    ¬(mask i j = true ∧ mask j k = true ∧ mask k i = true)

/-- An adjacency profile is allowed in a triangle-free one-vertex extension
exactly when it is independent in the parent. -/
def IsIndependentProfile {n : ℕ} (parent : AdjMask n)
    (profile : Fin n → Bool) : Prop :=
  ∀ i j, parent i j = true →
    ¬(profile i = true ∧ profile j = true)

instance {n : ℕ} (mask : AdjMask n) : Decidable (IsSimpleMask mask) := by
  unfold IsSimpleMask
  infer_instance

instance {n : ℕ} (mask : AdjMask n) :
    Decidable (IsTriangleFreeMask mask) := by
  unfold IsTriangleFreeMask
  infer_instance

instance {n : ℕ} (parent : AdjMask n) (profile : Fin n → Bool) :
    Decidable (IsIndependentProfile parent profile) := by
  unfold IsIndependentProfile
  infer_instance

/-- Relabel a mask by a permutation of its vertex labels. -/
def relabelMask {n : ℕ} (mask : AdjMask n) (σ : Equiv.Perm (Fin n)) :
    AdjMask n :=
  fun i j ↦ mask (σ i) (σ j)

/-- Two masks are isomorphic when one is an exact relabelling of the other. -/
def MaskIso {n : ℕ} (left right : AdjMask n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), relabelMask left σ = right

theorem MaskIso.refl {n : ℕ} (mask : AdjMask n) : MaskIso mask mask := by
  refine ⟨Equiv.refl _, ?_⟩
  rfl

theorem relabelMask_relabelMask {n : ℕ} (mask : AdjMask n)
    (σ τ : Equiv.Perm (Fin n)) :
    relabelMask (relabelMask mask σ) τ =
      relabelMask mask (τ.trans σ) := by
  rfl

theorem MaskIso.trans {n : ℕ} {first second third : AdjMask n}
    (hfirst : MaskIso first second) (hsecond : MaskIso second third) :
    MaskIso first third := by
  rcases hfirst with ⟨σ, rfl⟩
  rcases hsecond with ⟨τ, rfl⟩
  exact ⟨τ.trans σ, relabelMask_relabelMask first σ τ⟩

/-- Restrict an `(n+1)`-vertex mask to its first `n` vertices. -/
def parentMask {n : ℕ} (mask : AdjMask (n + 1)) : AdjMask n :=
  fun i j ↦ mask i.castSucc j.castSucc

/-- Adjacency of the last vertex to the first `n` vertices. -/
def lastProfile {n : ℕ} (mask : AdjMask (n + 1)) : Fin n → Bool :=
  fun i ↦ mask i.castSucc (Fin.last n)

/-- Split `Fin (n+1)` into its first `n` points and its last point. -/
def splitLast (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Fin 1 :=
  (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).symm

/-- Extend a parent mask by one vertex having the given adjacency profile. -/
def extendMask {n : ℕ} (parent : AdjMask n)
    (profile : Fin n → Bool) : AdjMask (n + 1) :=
  fun i j ↦
    match splitLast n i, splitLast n j with
    | Sum.inl a, Sum.inl b => parent a b
    | Sum.inl a, Sum.inr _ => profile a
    | Sum.inr _, Sum.inl b => profile b
    | Sum.inr _, Sum.inr _ => false

@[simp]
theorem splitLast_castSucc {n : ℕ} (i : Fin n) :
    splitLast n i.castSucc = Sum.inl i := by
  simp [splitLast]

@[simp]
theorem splitLast_last (n : ℕ) :
    splitLast n (Fin.last n) = Sum.inr 0 := by
  simp [splitLast]

@[simp]
theorem extendMask_castSucc_castSucc {n : ℕ} (parent : AdjMask n)
    (profile : Fin n → Bool) (i j : Fin n) :
    extendMask parent profile i.castSucc j.castSucc = parent i j := by
  simp [extendMask]

@[simp]
theorem extendMask_castSucc_last {n : ℕ} (parent : AdjMask n)
    (profile : Fin n → Bool) (i : Fin n) :
    extendMask parent profile i.castSucc (Fin.last n) = profile i := by
  simp [extendMask]

@[simp]
theorem extendMask_last_castSucc {n : ℕ} (parent : AdjMask n)
    (profile : Fin n → Bool) (i : Fin n) :
    extendMask parent profile (Fin.last n) i.castSucc = profile i := by
  simp [extendMask]

@[simp]
theorem extendMask_last_last {n : ℕ} (parent : AdjMask n)
    (profile : Fin n → Bool) :
    extendMask parent profile (Fin.last n) (Fin.last n) = false := by
  simp [extendMask]

/-- Extend a parent permutation by fixing the last vertex. -/
def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).symm |>.trans
    ((Equiv.sumCongr σ (Equiv.refl (Fin 1))).trans finSumFinEquiv)

@[simp]
theorem liftPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPerm σ i.castSucc = (σ i).castSucc := by
  simp only [liftPerm, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castSucc, Equiv.sumCongr_apply]
  apply Fin.ext
  rfl

@[simp]
theorem liftPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPerm σ (Fin.last n) = Fin.last n := by
  simp only [liftPerm, Equiv.trans_apply, finSumFinEquiv_symm_last,
    Equiv.sumCongr_apply]
  apply Fin.ext
  simp

theorem parentMask_isSimple {n : ℕ} {mask : AdjMask (n + 1)}
    (hsimple : IsSimpleMask mask) : IsSimpleMask (parentMask mask) := by
  exact ⟨fun i ↦ hsimple.1 i.castSucc,
    fun i j ↦ hsimple.2 i.castSucc j.castSucc⟩

theorem parentMask_isTriangleFree {n : ℕ} {mask : AdjMask (n + 1)}
    (htriangle : IsTriangleFreeMask mask) :
    IsTriangleFreeMask (parentMask mask) := by
  intro i j k h
  exact htriangle i.castSucc j.castSucc k.castSucc h

theorem relabel_to_extension {n : ℕ} {mask : AdjMask (n + 1)}
    (hsimple : IsSimpleMask mask) (σ : Equiv.Perm (Fin n)) :
    relabelMask mask (liftPerm σ) =
      extendMask (relabelMask (parentMask mask) σ)
        (fun i ↦ lastProfile mask (σ i)) := by
  funext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simpa [relabelMask] using hsimple.1 (Fin.last n)
  · simpa [relabelMask, lastProfile] using
      hsimple.2 (Fin.last n) ((σ _).castSucc)
  · simp [relabelMask, lastProfile]
  · simp [relabelMask, parentMask]

theorem transformed_profile_independent {n : ℕ}
    {mask : AdjMask (n + 1)} (hsimple : IsSimpleMask mask)
    (htriangle : IsTriangleFreeMask mask) (σ : Equiv.Perm (Fin n))
    (parentRepresentative : AdjMask n)
    (hparent : relabelMask (parentMask mask) σ = parentRepresentative) :
    IsIndependentProfile parentRepresentative
      (fun i ↦ lastProfile mask (σ i)) := by
  intro i j hij hprofile
  have hij' :
      mask (σ i).castSucc (σ j).castSucc = true := by
    have := congrFun (congrFun hparent i) j
    exact this.trans hij
  have hilast : mask (σ i).castSucc (Fin.last n) = true := hprofile.1
  have hjlast : mask (σ j).castSucc (Fin.last n) = true := hprofile.2
  apply htriangle (σ i).castSucc (σ j).castSucc (Fin.last n)
  exact ⟨hij', hjlast, (hsimple.2 _ _).trans hilast⟩

/-- Bit index for the unordered pair `{i,j}`, in recursive column-major order.
The first `choose(n,2)` bits describe the parent on `Fin n`; the next `n`
bits describe the last vertex's profile. -/
def pairBitIndex (i j : ℕ) : ℕ :=
  Nat.choose (max i j) 2 + min i j

/-- Decode a natural number into a symmetric, loopless adjacency mask. -/
def codeMask (n code : ℕ) : AdjMask n :=
  fun i j ↦
    if i = j then false else code.testBit (pairBitIndex i j)

theorem codeMask_isSimple (n code : ℕ) : IsSimpleMask (codeMask n code) := by
  constructor
  · intro i
    simp [codeMask]
  · intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [codeMask, hij, hji, pairBitIndex, max_comm, min_comm]

/-- Boolean adjacency mask of an actual finite simple graph. -/
def graphMask {n : ℕ} (graph : SimpleGraph (Fin n))
    [DecidableRel graph.Adj] : AdjMask n :=
  fun i j ↦ decide (graph.Adj i j)

theorem graphMask_isSimple {n : ℕ} (graph : SimpleGraph (Fin n))
    [DecidableRel graph.Adj] : IsSimpleMask (graphMask graph) := by
  constructor
  · intro i
    simp [graphMask]
  · intro i j
    simp [graphMask, graph.adj_comm]

theorem graphMask_isTriangleFree {n : ℕ} (graph : SimpleGraph (Fin n))
    [DecidableRel graph.Adj] (htriangle : graph.CliqueFree 3) :
    IsTriangleFreeMask (graphMask graph) := by
  intro i j k h
  simp only [graphMask, decide_eq_true_eq] at h
  apply htriangle {i, j, k}
  rw [SimpleGraph.is3Clique_triple_iff]
  exact ⟨h.1, (graph.adj_comm _ _).mp h.2.2, h.2.1⟩

/-- The simple graph represented by a mask together with its checked
looplessness and symmetry. -/
def graphOfSimpleMask {n : ℕ} (mask : AdjMask n)
    (hsimple : IsSimpleMask mask) : SimpleGraph (Fin n) where
  Adj i j := mask i j = true
  symm i j hij := by
    change mask j i = true
    rw [← hsimple.2 i j]
    exact hij
  loopless := ⟨fun i hi ↦ by
    change mask i i = true at hi
    rw [hsimple.1 i] at hi
    simp at hi⟩

/-- The graph represented by a natural adjacency code. -/
def graphOfCode (n code : ℕ) : SimpleGraph (Fin n) :=
  graphOfSimpleMask (codeMask n code) (codeMask_isSimple n code)

@[simp]
theorem graphOfCode_adj {n code : ℕ} (i j : Fin n) :
    (graphOfCode n code).Adj i j ↔ codeMask n code i j = true := by
  simp [graphOfCode, graphOfSimpleMask]

theorem relabel_graphMask {n : ℕ} (graph : SimpleGraph (Fin n))
    [DecidableRel graph.Adj] (σ : Equiv.Perm (Fin n)) :
    relabelMask (graphMask graph) σ = graphMask (graph.comap σ) := by
  rfl

/-- Decode a profile from its low `n` bits. -/
def codeProfile (n code : ℕ) : Fin n → Bool :=
  fun i ↦ code.testBit i

/-- Encode a Boolean profile as a binary natural number.  This is used only
to address the row-major transition table; the checked transition itself also
records and verifies the decoded profile. -/
def profileCodeOf {n : ℕ} (profile : Fin n → Bool) : ℕ :=
  ∑ i, if profile i then 2 ^ i.val else 0

/-- A compact, always-valid permutation witness: each pair of natural numbers
denotes a transposition, with indices reduced modulo the vertex count. -/
def permutationOfSwaps (n : ℕ) :
    List (ℕ × ℕ) → Equiv.Perm (Fin (n + 1))
  | [] => Equiv.refl _
  | (a, b) :: swaps =>
      (Equiv.swap
        ⟨a % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
        ⟨b % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩).trans
        (permutationOfSwaps n swaps)

/-- One untrusted generated transition from a parent orbit/profile pair to a
child orbit, together with a compact relabelling witness. -/
structure Transition (n : ℕ) where
  parentIndex : ℕ
  profileCode : ℕ
  childIndex : ℕ
  swaps : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- All data needed to check one induction step of an orbit classification. -/
structure ExtensionCertificate (n : ℕ) where
  parentCodes : List ℕ
  childCodes : List ℕ
  /-- One transition row per parent, indexed within the row by `profileCode`.
  Entries for non-independent profiles are harmless padding and are never
  consumed.  Keeping the rows separate lets generated proofs check one parent
  without normalizing the entire order-eight table. -/
  transitionRows : Array (Array (Transition n))
  deriving Repr

def ExtensionCertificate.findTransition {n : ℕ}
    (certificate : ExtensionCertificate n)
    (parentIndex : ℕ) (profile : Fin n → Bool) : Option (Transition n) :=
  certificate.transitionRows[parentIndex]? >>= fun row ↦
    row[profileCodeOf profile]?

def Transition.SoundAt {n : ℕ} (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length)
    (profile : Fin n → Bool) (transition : Transition n) : Prop :=
  transition.parentIndex = parentIndex ∧
  (∀ i, codeProfile n transition.profileCode i = profile i) ∧
  ∃ childIndex : Fin certificate.childCodes.length,
    transition.childIndex = childIndex ∧
    ∀ i j,
      relabelMask
          (extendMask
            (codeMask n (certificate.parentCodes.get parentIndex)) profile)
          (permutationOfSwaps n transition.swaps) i j =
        codeMask (n + 1) (certificate.childCodes.get childIndex) i j

instance {n : ℕ} (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length)
    (profile : Fin n → Bool) (transition : Transition n) :
    Decidable (transition.SoundAt certificate parentIndex profile) := by
  unfold Transition.SoundAt
  infer_instance

/-- The validity obligation for one parent/profile pair. -/
def ExtensionCertificate.ValidAt {n : ℕ}
    (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length)
    (profile : Fin n → Bool) : Prop :=
  IsIndependentProfile
      (codeMask n (certificate.parentCodes.get parentIndex)) profile →
    match certificate.findTransition parentIndex profile with
    | some transition => transition.SoundAt certificate parentIndex profile
    | none => False

/-- Executable form of the obligation for one parent/profile pair. -/
def ExtensionCertificate.validAtCheck {n : ℕ}
    (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length)
    (profile : Fin n → Bool) : Bool :=
  if IsIndependentProfile
      (codeMask n (certificate.parentCodes.get parentIndex)) profile then
    match certificate.findTransition parentIndex profile with
    | some transition =>
        decide (transition.SoundAt certificate parentIndex profile)
    | none => false
  else
    true

private theorem if_decide_eq_true_iff_imp (P Q : Prop)
    [Decidable P] [Decidable Q] :
    (if P then decide Q else true) = true ↔ (P → Q) := by
  by_cases hP : P <;> simp [hP]

theorem ExtensionCertificate.validAtCheck_eq_true_iff {n : ℕ}
    (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length)
    (profile : Fin n → Bool) :
    certificate.validAtCheck parentIndex profile = true ↔
      certificate.ValidAt parentIndex profile := by
  unfold ExtensionCertificate.validAtCheck ExtensionCertificate.ValidAt
  cases hfind : certificate.findTransition parentIndex profile with
  | none =>
      simpa using if_decide_eq_true_iff_imp
        (IsIndependentProfile
          (codeMask n (certificate.parentCodes.get parentIndex)) profile)
        False
  | some transition =>
      simpa using if_decide_eq_true_iff_imp
        (IsIndependentProfile
          (codeMask n (certificate.parentCodes.get parentIndex)) profile)
        (transition.SoundAt certificate parentIndex profile)

/-- Exact validity predicate checked on generated transition data. -/
def ExtensionCertificate.Valid {n : ℕ}
    (certificate : ExtensionCertificate n) : Prop :=
  ∀ (parentIndex : Fin certificate.parentCodes.length)
      (profile : Fin n → Bool),
    certificate.ValidAt parentIndex profile

/-- Validity restricted to one parent representative.  Generated data prove
this in small independent chunks, avoiding a single large reduction over the
entire transition table. -/
def ExtensionCertificate.ParentValid {n : ℕ}
    (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length) : Prop :=
  ∀ profile : Fin n → Bool, certificate.ValidAt parentIndex profile

/-- A non-independent profile has no extension obligation, independently of
the generated transition table. -/
theorem ExtensionCertificate.validAt_of_not_independent {n : ℕ}
    (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length)
    (profile : Fin n → Bool)
    (hprofile : ¬ IsIndependentProfile
      (codeMask n (certificate.parentCodes.get parentIndex)) profile) :
    certificate.ValidAt parentIndex profile := by
  unfold ExtensionCertificate.ValidAt
  intro hindependent
  exact (hprofile hindependent).elim

/-- Extend a Boolean profile on the first `n` vertices by its value at the
last vertex. -/
def extendProfile {n : ℕ} (profile : Fin n → Bool) (last : Bool) :
    Fin (n + 1) → Bool :=
  Fin.lastCases last profile

/-- A concrete, duplicate-free-enough enumeration of all Boolean profiles.
Unlike `Finset.univ.toList`, this recursion is fully executable in the kernel. -/
def allProfiles : (n : ℕ) → List (Fin n → Bool)
  | 0 => [fun i ↦ Fin.elim0 i]
  | n + 1 =>
      (allProfiles n).flatMap fun profile ↦
        [extendProfile profile false, extendProfile profile true]

theorem mem_allProfiles {n : ℕ} (profile : Fin n → Bool) :
    profile ∈ allProfiles n := by
  induction n with
  | zero =>
      have hprofile : profile = fun i ↦ Fin.elim0 i := by
        funext i
        exact Fin.elim0 i
      simp [allProfiles, hprofile]
  | succ n ih =>
      let parent : Fin n → Bool := fun i ↦ profile i.castSucc
      have hparent : parent ∈ allProfiles n := ih parent
      have hprofile :
          profile = extendProfile parent (profile (Fin.last n)) := by
        funext i
        cases i using Fin.lastCases <;> simp [extendProfile, parent]
      rw [hprofile, allProfiles]
      apply List.mem_flatMap.mpr
      refine ⟨parent, hparent, ?_⟩
      cases profile (Fin.last n) <;> simp

/-- Executable check for one row of parent/profile transitions. -/
def ExtensionCertificate.parentCheck {n : ℕ}
    (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length) : Bool :=
  (allProfiles n).all
    fun profile ↦ certificate.validAtCheck parentIndex profile

theorem ExtensionCertificate.parentCheck_eq_true_iff {n : ℕ}
    (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length) :
    certificate.parentCheck parentIndex = true ↔
      certificate.ParentValid parentIndex := by
  simp only [ExtensionCertificate.parentCheck, List.all_eq_true,
    ExtensionCertificate.validAtCheck_eq_true_iff,
    ExtensionCertificate.ParentValid]
  constructor
  · intro h profile
    exact h profile (mem_allProfiles profile)
  · intro h profile _
    exact h profile

/-- Reconstruct validity for one parent from separately checked entries in the
explicit `allProfiles` enumeration.  Generated profile shards use this lemma
to avoid reducing the monolithic executable `parentCheck`. -/
theorem ExtensionCertificate.parentValid_of_allProfiles {n : ℕ}
    (certificate : ExtensionCertificate n)
    (parentIndex : Fin certificate.parentCodes.length)
    (h : ∀ index : Fin (allProfiles n).length,
      certificate.ValidAt parentIndex ((allProfiles n).get index)) :
    certificate.ParentValid parentIndex := by
  intro profile
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp (mem_allProfiles profile)
  rw [← hindex]
  exact h index

/-- Compact executable checker for an extension certificate.  Writing the
two finite universal quantifiers as Boolean `Finset.all` avoids asking typeclass
resolution to synthesize a decision procedure for a function-space `forall`.
That keeps both elaboration and generated proof terms small. -/
def ExtensionCertificate.check {n : ℕ}
    (certificate : ExtensionCertificate n) : Bool :=
  (List.ofFn fun parentIndex : Fin certificate.parentCodes.length ↦
      parentIndex).all
    fun parentIndex ↦
      (allProfiles n).all
        fun profile ↦ certificate.validAtCheck parentIndex profile

theorem ExtensionCertificate.check_eq_true_iff {n : ℕ}
    (certificate : ExtensionCertificate n) :
    certificate.check = true ↔ certificate.Valid := by
  simp only [ExtensionCertificate.check, List.all_eq_true,
    ExtensionCertificate.Valid,
    ExtensionCertificate.validAtCheck_eq_true_iff]
  constructor
  · intro h parentIndex profile
    have hparentIndex : parentIndex ∈
        List.ofFn (fun index : Fin certificate.parentCodes.length ↦ index) := by
      simp
    exact h parentIndex hparentIndex profile (mem_allProfiles profile)
  · intro h parentIndex _ profile _
    exact h parentIndex profile

instance {n : ℕ} (certificate : ExtensionCertificate n) :
    Decidable certificate.Valid :=
  if hcheck : certificate.check = true then
    isTrue (certificate.check_eq_true_iff.mp hcheck)
  else
    isFalse fun hvalid ↦
      hcheck (certificate.check_eq_true_iff.mpr hvalid)

/-- A list of codes covers every simple triangle-free mask up to relabelling. -/
def Covers (n : ℕ) (codes : List ℕ) : Prop :=
  ∀ mask : AdjMask n,
    IsSimpleMask mask → IsTriangleFreeMask mask →
      ∃ index : Fin codes.length,
        MaskIso mask (codeMask n (codes.get index))

/-- A checked mask cover classifies every triangle-free simple graph by one
of the coded representatives. -/
theorem Covers.classifyGraph {n : ℕ} {codes : List ℕ}
    (hcover : Covers n codes) (graph : SimpleGraph (Fin n))
    [DecidableRel graph.Adj] (htriangle : graph.CliqueFree 3) :
    ∃ index : Fin codes.length, ∃ σ : Equiv.Perm (Fin n),
      graph.comap σ = graphOfCode n (codes.get index) := by
  obtain ⟨index, σ, hiso⟩ :=
    hcover (graphMask graph) (graphMask_isSimple graph)
      (graphMask_isTriangleFree graph htriangle)
  refine ⟨index, σ, ?_⟩
  apply SimpleGraph.ext
  funext i j
  have hadj := congrFun (congrFun hiso i) j
  change decide (graph.Adj (σ i) (σ j)) =
    codeMask n (codes.get index) i j at hadj
  apply propext
  calc
    graph.Adj (σ i) (σ j) ↔
        decide (graph.Adj (σ i) (σ j)) = true := by simp
    _ ↔ codeMask n (codes.get index) i j = true := by rw [hadj]

/-- The unique empty mask covers order zero. -/
theorem covers_zero : Covers 0 [0] := by
  intro mask _ _
  refine ⟨0, ⟨Equiv.refl _, ?_⟩⟩
  funext i
  exact Fin.elim0 i

/-- The mathematical soundness theorem for one checked extension table. -/
theorem covers_succ {n : ℕ} (certificate : ExtensionCertificate n)
    (hparent : Covers n certificate.parentCodes)
    (hvalid : certificate.Valid) :
    Covers (n + 1) certificate.childCodes := by
  intro mask hsimple htriangle
  obtain ⟨parentIndex, σ, hparentIso⟩ :=
    hparent (parentMask mask) (parentMask_isSimple hsimple)
      (parentMask_isTriangleFree htriangle)
  let profile : Fin n → Bool := fun i ↦ lastProfile mask (σ i)
  have hprofile : IsIndependentProfile
      (codeMask n (certificate.parentCodes.get parentIndex)) profile :=
    transformed_profile_independent hsimple htriangle σ _ hparentIso
  have htransition := hvalid parentIndex profile hprofile
  cases hfind : certificate.findTransition parentIndex profile with
  | none => simp [hfind] at htransition
  | some transition =>
      rw [hfind] at htransition
      rcases htransition with
        ⟨htransitionParent, htransitionProfile, childIndex,
          hchildIndex, htransitionIso⟩
      refine ⟨childIndex, ?_⟩
      have hfirst : MaskIso mask
          (extendMask
            (codeMask n (certificate.parentCodes.get parentIndex)) profile) := by
        refine ⟨liftPerm σ, ?_⟩
        rw [relabel_to_extension hsimple σ, hparentIso]
      have hsecond : MaskIso
          (extendMask
            (codeMask n (certificate.parentCodes.get parentIndex)) profile)
          (codeMask (n + 1) (certificate.childCodes.get childIndex)) := by
        refine ⟨permutationOfSwaps n transition.swaps, ?_⟩
        funext i j
        exact htransitionIso i j
      exact hfirst.trans hsecond

end Erdos128.FiniteHostClassification
