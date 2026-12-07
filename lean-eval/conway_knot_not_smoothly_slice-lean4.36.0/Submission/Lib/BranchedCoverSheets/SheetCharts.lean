-- Adapted from: here:o011, x0085 on x0019 at 7593d3a, SheetCharts.lean
import Submission.Lib.BraidedSurface
import Submission.Lib.TraceGluing
import Submission.Lib.SliceHandle

namespace Submission.Lib.BranchedCoverSheets

open LeanEval.KnotTheory Submission.Lib.RibbonSurface Submission.Lib.BraidedSurface
open Set Filter Function Metric
open scoped Topology

private noncomputable def holeChart {d : ℕ} (i : Fin d) : Plane ≃ₜ Plane where
  toFun := hole i
  invFun := fun p => (4 * (((d : ℝ) + 1) * p.1 - ((i : ℝ) + 1)), 4 * ((d : ℝ) + 1) * p.2)
  left_inv p := by
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    delta hole; ext <;> simp <;> field_simp
    ring
  right_inv p := by
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    delta hole; ext <;> simp <;> field_simp
    ring
  continuous_toFun := by delta hole; fun_prop
  continuous_invFun := by fun_prop

private theorem open_disk : IsOpen (disk2 \ circle1) := by
  have he : disk2 \ circle1 = {p : Plane | p.1 ^ 2 + p.2 ^ 2 < 1} := by
    ext p
    change (p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ ¬ p.1 ^ 2 + p.2 ^ 2 = 1) ↔ p.1 ^ 2 + p.2 ^ 2 < 1
    exact lt_iff_le_and_ne.symm
  rw [he]
  exact isOpen_lt (by fun_prop) continuous_const

theorem domain_compact (d : ℕ) : IsCompact (domain d) :=
  Submission.Lib.SliceHandle.disk2_compact.diff
    (isOpen_iUnion fun i : Fin d => (holeChart i).isOpenMap _ open_disk)

theorem interior_nhds {d : ℕ} {p : Plane} (hp : p ∈ domain d) (hn : p ∉ rim d) : domain d ∈ 𝓝 p := by
  let U := (disk2 \ circle1) \ ⋃ i : Fin d, hole i '' disk2
  have op : IsOpen U := open_disk.sdiff (isClosed_iUnion_of_finite fun i =>
    (holeChart i).isClosedMap _ Submission.Lib.SliceHandle.disk2_compact.isClosed)
  have hm : p ∈ U := by
    refine ⟨⟨hp.1,fun h => hn (Or.inl h)⟩,?_⟩
    intro h
    obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp h
    by_cases hc : x ∈ circle1
    · exact hn (Or.inr (mem_iUnion_of_mem i ⟨x,hc,he⟩))
    · exact hp.2 (mem_iUnion_of_mem i ⟨x,⟨hx,hc⟩,he⟩)
  refine mem_of_superset (op.mem_nhds hm) fun x hx => ⟨hx.1.1,?_⟩
  intro h
  obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp h
  exact hx.2 (mem_iUnion_of_mem i ⟨y,hy.1,he⟩)

theorem positive_bijective {p : Plane → ℂ} {a : Plane} (h : PositiveAt p a) :
    Bijective (fderiv ℝ p a) := by
  let A := fderiv ℝ p a
  let v := A (1,0)
  let w := A (0,1)
  let δ := v.re * w.im - w.re * v.im
  have hδ : 0 < δ := h
  have hk : Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have split : x = x.1 • (1,0) + x.2 • (0,1) := by ext <;> simp
    have eq : x.1 • v + x.2 • w = 0 := by
      dsimp only [v,w]
      rw [← map_smul, ← map_smul, ← map_add, ← split]; exact hx
    have re := congrArg Complex.reCLM eq
    have im := congrArg Complex.imCLM eq
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at re im
    change x.1 * v.re + x.2 * w.re = 0 at re
    change x.1 * v.im + x.2 * w.im = 0 at im
    have e1 : x.1 * δ = 0 := by dsimp [δ]; linear_combination w.im * re - w.re * im
    have e2 : x.2 * δ = 0 := by dsimp [δ]; linear_combination v.re * im - v.im * re
    exact Prod.ext ((mul_eq_zero.mp e1).resolve_right hδ.ne') ((mul_eq_zero.mp e2).resolve_right hδ.ne')
  exact ⟨hk, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp [Module.finrank_prod,Complex.finrank_real_complex])).mp hk⟩

private theorem bijOn_of_fiber {E : Type*} (n : ℕ) {s : Set E} (g : Fin n → E)
    (a : s ≃ Fin n) (all : ∀ x ∈ s, ∃ i, g i = x) : BijOn g univ s := by
  classical
  choose k hk using fun j : Fin n => all (a.symm j).val (a.symm j).property
  have ik : Injective k := by
    intro i j e
    apply a.symm.injective
    exact Subtype.ext ((hk i).symm.trans ((congrArg g e).trans (hk j)))
  have sk := (Finite.injective_iff_surjective.mp ik)
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    obtain ⟨j,rfl⟩ := sk i
    exact (hk j).symm ▸ (a.symm j).property
  · intro i _ j _ he
    obtain ⟨a',rfl⟩ := sk i
    obtain ⟨b',rfl⟩ := sk j
    exact congrArg k (a.symm.injective (Subtype.ext ((hk a').symm.trans (he.trans (hk b')))))
  · intro x hx
    obtain ⟨i,hi⟩ := all x hx
    exact ⟨i,mem_univ _,hi⟩

/-- Around every regular value, including on the base circle, the complete
fiber in the planar ribbon surface is enumerated by smooth local sections. -/
theorem regular_sections {d n : ℕ} (P : Projection d n) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hreg : z ∉ P.base '' (P.ramification : Set Plane)) :
    ∃ g : Fin n → ℂ → Plane, (∀ i, ContDiffAt ℝ (⊤ : ℕ∞) (g i) z) ∧
      ∀ᶠ y in 𝓝 z, ‖y‖ ≤ 1 → BijOn (fun i => g i y) univ {a ∈ domain d | P.base a = y} := by
  classical
  let e := (P.sheets z hz hreg).some
  let x := fun i : Fin n => (e.symm i).val
  have eq (i : Fin n) : P.base (x i) = z := (e.symm i).property.2
  have reg (i : Fin n) : Injective (fderiv ℝ P.base (x i)) :=
    (positive_bijective (P.regular _ (e.symm i).property.1 (fun h => hreg ⟨_,h,eq i⟩))).1
  choose g hg hinv using fun i => Submission.Lib.TraceGluing.local_left_inverse P.smooth.contDiffAt (reg i)
  let U (i : Fin n) := interior {p : Plane | g i (P.base p) = p}
  have op : IsOpen (⋃ i, U i) := isOpen_iUnion fun _ => isOpen_interior
  have here (i : Fin n) : x i ∈ U i := mem_interior_iff_mem_nhds.mpr (hinv i)
  have surj (p : Plane) (hp : p ∈ domain d) (he : P.base p = z) : p ∈ ⋃ i, U i := by
    let a : {a : Plane // a ∈ domain d ∧ P.base a = z} := ⟨p,hp,he⟩
    exact mem_iUnion_of_mem (e a) (by simpa [x, a] using here (e a))
  have bad := ((domain_compact d).diff op).image P.smooth.continuous
  have avoids : z ∉ P.base '' (domain d \ ⋃ i, U i) := by
    rintro ⟨p,⟨hp,hp'⟩,he⟩
    exact hp' (surj p hp he)
  have crit := (P.ramification.finite_toSet.image P.base).isClosed
  refine ⟨g,fun i => eq i ▸ hg i,?_⟩
  filter_upwards [bad.isClosed.isOpen_compl.mem_nhds avoids, crit.isOpen_compl.mem_nhds hreg] with y hy hr hyr
  apply bijOn_of_fiber n _ (P.sheets y hyr hr).some
  rintro p ⟨hp,he⟩
  have cover : p ∈ ⋃ i, U i := by
    by_contra hn
    exact hy ⟨p,⟨hp,hn⟩,he⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp cover
  exact ⟨i,he ▸ (interior_subset hi : g i (P.base p) = p)⟩

/-- Projection from the compact punctured planar surface to the closed base disk. -/
def baseMap {d n : ℕ} (P : Projection d n) : domain d → closedBall (0 : ℂ) 1 :=
  fun a => ⟨P.base a, mem_closedBall_zero_iff.mpr (P.toDisk a a.property)⟩

def regularBase {d n : ℕ} (P : Projection d n) : Set (closedBall (0 : ℂ) 1) :=
  {z | z.val ∉ P.base '' (P.ramification : Set Plane)}

theorem baseMap_continuous {d n : ℕ} (P : Projection d n) : Continuous (baseMap P) :=
  (P.smooth.continuous.comp continuous_subtype_val).subtype_mk _

private theorem regular_image_nhds {d n : ℕ} (P : Projection d n) {a : domain d}
    (reg : baseMap P a ∈ regularBase P) {U : Set (domain d)} (hu : IsOpen U) (ha : a ∈ U) :
    baseMap P '' U ∈ 𝓝 (baseMap P a) := by
  obtain ⟨O,ho,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨g,sg,branches⟩ := regular_sections P (P.toDisk a a.property) reg
  obtain ⟨i,_,hi⟩ := (branches.self_of_nhds (P.toDisk a a.property)).surjOn (a := a.val) ⟨a.property,rfl⟩
  have hmem : g i (P.base a) ∈ O := by rw [show g i (P.base a) = a.val from hi]; exact ha
  have hits : ∀ᶠ y in 𝓝 (P.base a), g i y ∈ O :=
    (sg i).continuousAt.preimage_mem_nhds (ho.mem_nhds hmem)
  have hy : ∀ᶠ (z : closedBall (0 : ℂ) 1) in 𝓝 (baseMap P a), (fun y => (‖y‖ ≤ 1 →
      BijOn (fun j => g j y) univ {p ∈ domain d | P.base p = y}) ∧ g i y ∈ O) (z : ℂ) :=
    (continuous_subtype_val.continuousAt (x := baseMap P a)).preimage_mem_nhds (branches.and hits)
  filter_upwards [hy] with z hz
  obtain ⟨hp,he⟩ := (hz.1 (mem_closedBall_zero_iff.mp z.property)).mapsTo (mem_univ i)
  exact ⟨⟨g i z,hp⟩,hz.2,Subtype.ext he⟩

/-- Away from branch values the restricted map is an ordinary covering,
including its restriction at points of the boundary circle. -/
theorem covering_regular {d n : ℕ} (P : Projection d n) :
    IsCoveringMapOn (baseMap P) (regularBase P) := by
  let _ := isCompact_iff_compactSpace.mp (domain_compact d)
  have fc := baseMap_continuous P
  have oreg : IsOpen (regularBase P) :=
    (P.ramification.finite_toSet.image P.base).isClosed.isOpen_compl.preimage continuous_subtype_val
  have image_open {U : Set (domain d)} (hu : IsOpen U) (hg : U ⊆ baseMap P ⁻¹' regularBase P) :
      IsOpen (baseMap P '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a,ha,rfl⟩
    exact regular_image_nhds P (hg ha) hu ha
  apply IsCoveringMapOn.of_isLocalHomeomorphOn fc
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro a ha
  have hinj := positive_bijective (P.regular a a.property (fun he => ha ⟨a.val,he,rfl⟩))
  obtain ⟨g,_,inv⟩ := Submission.Lib.TraceGluing.local_left_inverse P.smooth.contDiffAt hinj.1
  obtain ⟨O,hs,ho,hp⟩ := _root_.mem_nhds_iff.mp inv
  let U := ((Subtype.val : domain d → Plane) ⁻¹' O) ∩ baseMap P ⁻¹' regularBase P
  have ou : IsOpen U := (ho.preimage continuous_subtype_val).inter (oreg.preimage fc)
  refine ⟨U,ou.mem_nhds ⟨hp,ha⟩,
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (fc.comp continuous_subtype_val) ?_ ?_⟩
  · intro u v he
    apply Subtype.ext
    apply Subtype.ext
    have hval := congrArg (fun z : closedBall (0 : ℂ) 1 => g z.val) he
    exact (hs u.property.1).symm.trans (hval.trans (hs v.property.1))
  · intro T hT
    change IsOpen ((baseMap P ∘ Subtype.val) '' T)
    rw [image_comp]
    apply image_open (ou.isOpenMap_subtype_val T hT)
    rintro _ ⟨x,_,rfl⟩
    exact x.property.2

end Submission.Lib.BranchedCoverSheets
