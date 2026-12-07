-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, BorelNormal.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, BorelNormal.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.BorelDegree

/-! Local relative homology of the actual finite Borel normal bundle. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell

open Set Module Topology Projectivization CellHomology RealCell
open scoped LinearAlgebra.Projectivization

variable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private abbrev Rep := {v : V × W // v ≠ 0}

/-- Open set of projective lines with nonzero negative normal coordinate. -/
def normalNonzero : Set (ℙ ℂ (V × W)) :=
  (mk' ℂ : Rep V W → _) '' {z | z.val.1 ≠ 0}

theorem normalNonzero_mk (v : V × W) (hv : v ≠ 0) :
    mk ℂ v hv ∈ normalNonzero V W ↔ v.1 ≠ 0 := by
  constructor
  · rintro ⟨w,hw,he⟩ h
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ..).mp he
    exact hw (by rw [← hc]; simp [h])
  · exact fun h => ⟨⟨v,hv⟩,h,rfl⟩

theorem normalNonzero_open : IsOpen (normalNonzero V W) :=
  isOpenQuotientMap_mk'.isOpenMap _ (isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const)

theorem axis_closed : IsClosed (axisSet V W) := by
  apply isQuotientMap_mk'.isClosed_preimage.mp
  rw [show (mk' ℂ : Rep V W → _) ⁻¹' axisSet V W = {z | z.val.2 = 0} by
    ext v; exact mem_axis_iff V W v.val v.property]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

theorem axis_subset_normal : axisSet V W ⊆ normalNonzero V W := by
  intro p
  induction p with | h v hv =>
    rw [mem_axis_iff,normalNonzero_mk]
    exact fun hw hx => hv (Prod.ext hx hw)

private abbrev R := (mk' ℂ : Rep V W → _) ⁻¹' normalNonzero V W
private abbrev π : R V W → normalNonzero V W := (normalNonzero V W).restrictPreimage (mk' ℂ)
private theorem π_open : IsOpenQuotientMap (π V W) :=
  isOpenQuotientMap_mk'.restrictPreimage _

private def ray (v : V) (hv : v ≠ 0) (w : W) : normalNonzero V W :=
  ⟨mk ℂ (v,w) (fun e => hv (congrArg Prod.fst e)),(normalNonzero_mk ..).mpr hv⟩

private theorem first_ne (z : R V W) : z.val.val.1 ≠ 0 := (normalNonzero_mk ..).mp z.property

private def shrinkAux : C(unitInterval × normalNonzero V W,normalNonzero V W) := by
  let q := Prod.map (id : unitInterval → unitInterval) (π V W)
  let F : C(unitInterval × R V W,normalNonzero V W) := {
    toFun z := ray V W z.2.val.val.1 (first_ne V W z.2) ((z.1.val : ℂ) • z.2.val.val.2)
    continuous_toFun := by apply Continuous.subtype_mk; apply Projectivization.continuous_mk; fun_prop }
  refine descend q (IsOpenQuotientMap.id.prodMap (π_open V W)).isQuotientMap F ?_
  intro x y he
  have ht : x.1 = y.1 := congrArg (fun p : unitInterval × normalNonzero V W => p.1) he
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ..).mp (congrArg Subtype.val (congrArg Prod.snd he))
  apply Subtype.ext
  apply (mk_eq_mk_iff' ..).mpr
  have hvc : c • y.2.val.val.1 = x.2.val.val.1 := congrArg Prod.fst hc
  refine ⟨c,Prod.ext hvc ?_⟩
  change c • ((y.1.val : ℂ) • y.2.val.val.2) = (x.1.val : ℂ) • x.2.val.val.2
  rw [ht,smul_comm,show c • y.2.val.val.2 = x.2.val.val.2 from congrArg Prod.snd hc]

private theorem shrink_rep (t : unitInterval) (z : R V W) :
    shrinkAux V W (t,π V W z) = ray V W z.val.val.1 (first_ne V W z) ((t.val : ℂ) • z.val.val.2) := by
  unfold shrinkAux
  exact descend_eq _ _ _ _ (t,z)

private def axes := (Subtype.val : normalNonzero V W → _) ⁻¹' axisSet V W

private theorem shrink_one (p : normalNonzero V W) : shrinkAux V W (1,p) = p := by
  obtain ⟨z,rfl⟩ := (π_open V W).surjective p
  rw [shrink_rep]
  apply Subtype.ext
  change mk ℂ (_,((1:ℝ):ℂ) • _) _ = mk ℂ _ _
  simp

private theorem shrink_zero (p : normalNonzero V W) : shrinkAux V W (0,p) ∈ axes V W := by
  obtain ⟨z,rfl⟩ := (π_open V W).surjective p
  rw [shrink_rep]
  exact (mem_axis_iff V W _ _).mpr (by simp)

private theorem shrink_in_axis (t : unitInterval) (p : normalNonzero V W) (hp : p ∈ axes V W) :
    shrinkAux V W (t,p) ∈ axes V W := by
  obtain ⟨z,rfl⟩ := (π_open V W).surjective p
  have hz := (mem_axis_iff V W z.val.val z.val.property).mp hp
  rw [shrink_rep]
  exact (mem_axis_iff V W _ _).mpr (by simp [hz])

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem axis_retract (k : ℕ) : ExactMod (exitSet E (axes V W)) k := by
  let P := normalNonzero V W
  let i : C(P,P) := (shrinkAux V W).comp ((ContinuousMap.const P 0).prodMk (.id P))
  let H : (i.comp (.id P)).Homotopy (.id P) := {
    toContinuousMap := shrinkAux V W
    map_zero_left := fun _ => rfl
    map_one_left := shrink_one V W }
  apply exit_retract E (ContinuousMap.id P) i (B := univ) (fun _ _ => trivial) (fun p _ => shrink_zero V W p)
    H.symm (fun t p h => shrink_in_axis V W _ p h)
  rw [show exitSet E (univ : Set P) = univ from eq_univ_of_forall (fun _ => Or.inr trivial)]
  exact exactMod_univ _

omit [NormedSpace ℝ E] in
theorem exit_open {X : Type*} [TopologicalSpace X] {U : Set X} (hu : IsOpen U) :
    IsOpen (exitSet E U) :=
  (isOpen_ne_fun continuous_fst continuous_const).union (hu.preimage continuous_snd)

omit [NormedSpace ℝ E] in
theorem normal_between (k : ℕ) :
    ExactMod ((Subtype.val : exitSet E (normalNonzero V W) → _) ⁻¹' exitSet E (axisSet V W)) k := by
  let P := normalNonzero V W
  let B := exitSet E P
  let j : C(E × P,B) := {
    toFun x := ⟨(x.1,x.2.val),Or.inr x.2.property⟩
    continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp _ (exit_open E (normalNonzero_open V W)).isOpenEmbedding_subtypeVal
      (IsOpenEmbedding.id.prodMap (normalNonzero_open V W).isOpenEmbedding_subtypeVal)
  let U : Set B := {x | x.val.1 ≠ 0}
  apply (exactMod_excision j hj (A := (Subtype.val : B → _) ⁻¹' exitSet E (axisSet V W))
    (isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const :
    IsOpen U) (fun _ h => Or.inl h) ?_ k).mpr (axis_retract V W E k)
  intro x
  rcases x.property with hx | hx
  · exact Or.inr hx
  · exact Or.inl ⟨(x.val.1,⟨_,hx⟩),Subtype.ext rfl⟩

/-- Finite Borel vector bundle, represented by projective coordinates with
nonzero auxiliary component. The zero section is the complement of the
normal exit. Its relative groups agree with the compactified fixed pair. -/
def borelBundle := (axisSet V W)ᶜ

def normalExit : Set (E × borelBundle V W) :=
  exitSet E ((Subtype.val : borelBundle V W → _) ⁻¹' normalNonzero V W)

omit [NormedSpace ℝ E] in
theorem normal_pair (k : ℕ) :
    ExactMod (normalExit V W E) (k+1) ↔ ExactMod (exitSet E (axisSet V W)) (k+1) := by
  let B := exitSet E (normalNonzero V W)
  let A := exitSet E (axisSet V W)
  have ha : A ⊆ B := fun _ h => h.imp_right fun hx => axis_subset_normal V W hx
  let j : C(E × borelBundle V W, E × ℙ ℂ (V × W)) :=
    (ContinuousMap.id E).prodMap ⟨Subtype.val,continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap (axis_closed V W).isOpen_compl.isOpenEmbedding_subtypeVal
  have equiv := exactMod_excision j hj (exit_open E (normalNonzero_open V W)) (Subset.rfl : B ⊆ B)
    (fun x => by
      by_cases hx : x.2 ∈ axisSet V W
      · exact Or.inr (Or.inr (axis_subset_normal V W hx))
      · exact Or.inl ⟨(x.1,⟨x.2,hx⟩),rfl⟩) (k+1)
  change ExactMod (j ⁻¹' B) (k+1) ↔ ExactMod A (k+1)
  rw [← equiv]
  exact ⟨fun h => exactMod_attach ha h (normal_between V W E _),
    fun h => exactMod_quotient ha h (normal_between V W E _)⟩

/-- Nonvanishing in the punctured negative bundle over the auxiliary
projective space occurs exactly in the fixed tower degrees. -/
theorem normal_degree [FiniteDimensional ℝ E] (d N k : ℕ) (h : 2 ≤ finrank ℝ E + 2*d) :
    ¬ ExactMod (normalExit (Coord d) (Coord N) E) (k+1) ↔
      BorelDegree.FixedDegree ((finrank ℝ E : ℤ)+2*d) (k+2) N := by
  rw [normal_pair,BorelDegree.fixed_degree_iff E d N (k+1) h]
  push_cast
  ring_nf

theorem normal_degree_all [FiniteDimensional ℝ E] (d N k : ℕ) :
    ¬ ExactMod (normalExit (Coord d) (Coord N) E) (k+1) ↔
      BorelDegree.FixedDegree ((finrank ℝ E : ℤ)+2*d) (k+2) N := by
  rw [normal_pair,BorelDegree.fixed_degree_all E d N (k+1)]
  push_cast
  ring_nf

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell
