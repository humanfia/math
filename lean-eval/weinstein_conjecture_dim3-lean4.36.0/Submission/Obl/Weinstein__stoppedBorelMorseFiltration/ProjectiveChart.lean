-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, ProjectiveChart.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, ProjectiveChart.lean.
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Attaching the affine chart in a finite projective approximation -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell

open Set Topology Projectivization
open scoped LinearAlgebra.Projectivization

def descend {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : X → Y) (hq : IsQuotientMap q) (f : C(X,Z))
    (h : ∀ x y, q x = q y → f x = f y) : C(Y,Z) where
  toFun y := f (hq.surjective y).choose
  continuous_toFun := hq.continuous_iff.mpr (by
    convert f.continuous using 1
    ext x
    exact h _ _ (hq.surjective (q x)).choose_spec)

theorem descend_eq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : X → Y) (hq : IsQuotientMap q) (f : C(X,Z)) (h) (x : X) :
    descend q hq f h (q x) = f x := h _ _ (hq.surjective (q x)).choose_spec

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]

private abbrev Reps := {v : V × ℂ // v ≠ 0}
private abbrev quotientMap : Reps V → ℙ ℂ (V × ℂ) := mk' ℂ

/-- The chart whose last homogeneous coordinate is nonzero. -/
def affine : C(V, ℙ ℂ (V × ℂ)) where
  toFun v := mk ℂ (v, 1) (fun h => one_ne_zero (congrArg Prod.snd h))
  continuous_toFun := Projectivization.continuous_mk (by fun_prop) _

private theorem coordinates (v : Reps V) (w : V) :
    quotientMap V v = affine V w ↔ v.val.2 ≠ 0 ∧ (v.val.2)⁻¹ • v.val.1 = w := by
  change mk ℂ _ _ = mk ℂ _ _ ↔ _
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨c,h⟩
    have hc : c = v.val.2 := by simpa using congrArg Prod.snd h
    have hu : c • w = v.val.1 := congrArg Prod.fst h
    have hn : c ≠ 0 := by rintro rfl; exact v.property (by simpa using h.symm)
    exact ⟨hc ▸ hn, by rw [← hc, ← hu, inv_smul_smul₀ hn]⟩
  · rintro ⟨hn,rfl⟩
    exact ⟨_, Prod.ext (smul_inv_smul₀ hn _) (mul_one _)⟩

theorem affine_open : IsOpenEmbedding (affine V) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (affine V).continuous
  · intro a b h
    have h' := (coordinates V ⟨(a,1), fun h => one_ne_zero (congrArg Prod.snd h)⟩ b).mp h
    simpa using h'.2
  · intro U hU
    apply Projectivization.isQuotientMap_mk'.isOpen_preimage.mp
    let z : Reps V → ℂ := fun v => v.val.2
    let x : Reps V → V := fun v => v.val.1
    have hz : Continuous z := continuous_snd.comp continuous_subtype_val
    have hx : Continuous x := continuous_fst.comp continuous_subtype_val
    have heq : quotientMap V ⁻¹' ((affine V) '' U) =
        {v | z v ≠ 0} ∩ (fun v => (z v)⁻¹ • x v) ⁻¹' U := by
      ext v
      constructor
      · rintro ⟨w,hw,he⟩
        obtain ⟨hn,eqn⟩ := (coordinates V v w).mp he.symm
        exact ⟨hn, show (v.val.2)⁻¹ • v.val.1 ∈ U by rwa [eqn]⟩
      · rintro ⟨hn,hw⟩
        exact ⟨_,hw,((coordinates V v _).mpr ⟨hn,rfl⟩).symm⟩
    change IsOpen (quotientMap V ⁻¹' ((affine V) '' U))
    rw [heq]
    exact ((hz.continuousOn.inv₀ fun _ h => h).smul hx.continuousOn).isOpen_inter_preimage
      (isOpen_ne_fun hz continuous_const) hU

/-- The center of the affine chart is the normal coordinate line. -/
def center := affine V 0

def puncture : Set (ℙ ℂ (V × ℂ)) := {center V}ᶜ

private theorem center_iff (v : Reps V) : quotientMap V v = center V ↔ v.val.1 = 0 := by
  rw [center, coordinates]
  constructor
  · rintro ⟨hn,h⟩
    simpa [hn] using congrArg (fun w : V => v.val.2 • w) h
  · intro h
    exact ⟨fun hz => v.property (Prod.ext h hz), by simp [h]⟩

theorem center_closed : IsClosed ({center V} : Set (ℙ ℂ (V × ℂ))) := by
  apply Projectivization.isQuotientMap_mk'.isClosed_preimage.mp
  change IsClosed (quotientMap V ⁻¹' {center V})
  rw [show quotientMap V ⁻¹' {center V} = {v : Reps V | v.val.1 = 0} from
    Set.ext fun v => center_iff V v]
  exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const

theorem eq_center_of_subsingleton [Subsingleton V] (p : ℙ ℂ (V × ℂ)) : p = center V := by
  induction p with | h x hx =>
    exact (center_iff V ⟨x,hx⟩).mpr (Subsingleton.elim _ _)

private abbrev PunctReps := quotientMap V ⁻¹' puncture V
private abbrev π : PunctReps V → puncture V := (puncture V).restrictPreimage (quotientMap V)

private theorem quotient_open : IsOpenQuotientMap (π V) :=
  Projectivization.isOpenQuotientMap_mk'.restrictPreimage _

private theorem first_ne (v : PunctReps V) : v.val.val.1 ≠ 0 :=
  fun h => v.property ((center_iff V v.val).mpr h)

private def ray (v : V) (h : v ≠ 0) (z : ℂ) : puncture V :=
  ⟨mk ℂ (v,z) (fun he => h (congrArg Prod.fst he)),
    fun he => h ((center_iff V ⟨(v,z),fun h' => h (congrArg Prod.fst h')⟩).mp he)⟩

private theorem ray_scale {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) {z u c : ℂ}
    (hx : c • w = v) (hz : c * u = z) : ray V v hv z = ray V w hw u := by
  apply Subtype.ext
  exact (mk_eq_mk_iff' ..).mpr ⟨c,Prod.ext hx hz⟩

/-- Embed the projective hyperplane in the punctured projective space. -/
def includePlane : C(ℙ ℂ V, puncture V) := descend (mk' ℂ) isQuotientMap_mk'
  ⟨fun v => ray V v.val v.property 0, by
    exact (Projectivization.continuous_mk (continuous_subtype_val.prodMk continuous_const) _).subtype_mk _⟩
  (fun x y he => by
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ..).mp he
    exact ray_scale V x.property y.property hc (mul_zero c))

theorem includePlane_mk (v : V) (hv : v ≠ 0) :
    (includePlane V (mk ℂ v hv)).val = mk ℂ (v,0) (fun h => hv (congrArg Prod.fst h)) :=
  congrArg Subtype.val (show includePlane V (mk' ℂ ⟨v,hv⟩) = ray V v hv 0 from
    descend_eq _ _ _ _ (⟨v,hv⟩ : {w : V // w ≠ 0}))

/-- Project away the last coordinate off the center line. -/
def retractPlane : C(puncture V, ℙ ℂ V) := descend (π V) (quotient_open V).isQuotientMap
  ⟨fun v => mk ℂ v.val.val.1 (first_ne V v), by
    exact Projectivization.continuous_mk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _⟩
  (fun x y he => by
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ..).mp (congrArg Subtype.val he)
    exact (mk_eq_mk_iff' ..).mpr ⟨c,congrArg Prod.fst hc⟩)

theorem retract_include (v : ℙ ℂ V) : retractPlane V (includePlane V v) = v := by
  obtain ⟨w,rfl⟩ := (isQuotientMap_mk' (K := ℂ) (V := V)).surjective v
  rw [includePlane, descend_eq]
  let a : PunctReps V := ⟨⟨(w.val,0),fun h => w.property (congrArg Prod.fst h)⟩,
    fun h => w.property ((center_iff V _).mp h)⟩
  change retractPlane V (π V a) = _
  rw [retractPlane, descend_eq]
  rfl

/-- Scaling the final coordinate to zero retracts the complement of the
center onto the preceding projective space. -/
def punctureHomotopy : ((includePlane V).comp (retractPlane V)).Homotopy (.id _) := by
  let q := Prod.map (id : unitInterval → unitInterval) (π V)
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.id.prodMap (quotient_open V)
  let F : C(unitInterval × PunctReps V, puncture V) := {
    toFun p := ray V p.2.val.val.1 (first_ne V p.2) ((p.1.val : ℂ) * p.2.val.val.2)
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Projectivization.continuous_mk
      fun_prop }
  have hF (v w : unitInterval × PunctReps V) (he : q v = q w) : F v = F w := by
    have ht : v.1 = w.1 := congrArg (fun p : unitInterval × puncture V => p.1) he
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ..).mp
      (congrArg Subtype.val (show π V v.2 = π V w.2 from congrArg Prod.snd he))
    apply ray_scale V (first_ne V v.2) (first_ne V w.2) (congrArg Prod.fst hc)
    rw [ht, mul_left_comm, show c * w.2.val.val.2 = v.2.val.val.2 from congrArg Prod.snd hc]
  refine { toContinuousMap := descend q hq.isQuotientMap F hF, map_zero_left := ?_, map_one_left := ?_ }
  · intro p
    obtain ⟨v,rfl⟩ := (quotient_open V).surjective p
    change descend q _ F hF (q (0,v)) = includePlane V (retractPlane V (π V v))
    rw [descend_eq, retractPlane, descend_eq]
    change ray V _ (first_ne V v) ((0:ℂ)*_) = includePlane V (mk' ℂ ⟨_,first_ne V v⟩)
    rw [includePlane, descend_eq, zero_mul]
    rfl
  · intro p
    obtain ⟨v,rfl⟩ := (quotient_open V).surjective p
    change descend q _ F hF (q (1,v)) = π V v
    rw [descend_eq]
    apply Subtype.ext
    change mk ℂ (_, (1:ℂ)*_) _ = mk ℂ _ _
    simp only [one_mul]

/-- The deformation fixes every point of the embedded hyperplane. -/
theorem punctureHomotopy_plane (t : unitInterval) (x : ℙ ℂ V) :
    punctureHomotopy V (t, includePlane V x) = includePlane V x := by
  obtain ⟨w,rfl⟩ := (isQuotientMap_mk' (K := ℂ) (V := V)).surjective x
  have hi : includePlane V (mk' ℂ w) = ray V w.val w.property 0 := descend_eq _ _ _ _ w
  rw [hi]
  let a : PunctReps V := ⟨⟨(w.val,0),fun h => w.property (congrArg Prod.fst h)⟩,
    fun h => w.property ((center_iff V _).mp h)⟩
  have hr (v : PunctReps V) : punctureHomotopy V (t,π V v) =
      ray V v.val.val.1 (first_ne V v) ((t.val : ℂ) * v.val.val.2) := by
    change (punctureHomotopy V).toContinuousMap (Prod.map (id : unitInterval → _) (π V) (t,v)) = _
    unfold punctureHomotopy
    dsimp only
    rw [descend_eq]
    rfl
  change punctureHomotopy V (t,π V a) = π V a
  rw [hr]
  apply Subtype.ext
  change mk ℂ (w.val,(t.val : ℂ)*0) _ = mk ℂ _ _
  simp only [mul_zero]

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell
