import Submission.JordanComponents
import Submission.JordanSignedDistance

namespace Submission.JordanFrontier

open Function Set
open Submission.Components Submission.Separation

noncomputable section

attribute [local instance] finrank_real_complex_fact'

private def circleSphere :
    Circle ≃ₜ Metric.sphere (0 : ℂ) 1 where
  toFun z := ⟨z, z.2⟩
  invFun z := ⟨z, z.2⟩
  left_inv _ := Circle.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    continuous_subtype_val.subtype_mk fun z ↦ z.2
  continuous_invFun :=
    continuous_subtype_val.subtype_mk fun z ↦ z.2

/-- The boundary of the bounded complementary component of a Jordan curve
is the whole curve. The point is that omitting one parameter value would
give a logarithm of `z - x` on the boundary of the bounded component; Tietze
extension would then contradict its nonzero winding about `x`. -/
theorem frontier_bounded_component_eq_range
    (r : C(Circle, ℂ)) (hinj : Function.Injective r)
    {x : ℂ} (hx : x ∈ (Set.range r)ᶜ)
    (hxb :
      Bornology.IsBounded
        (connectedComponentIn (Set.range r)ᶜ x)) :
    frontier (connectedComponentIn (Set.range r)ᶜ x) =
      Set.range r := by
  let U := connectedComponentIn (Set.range r)ᶜ x
  have hsubset : frontier U ⊆ Set.range r := by
    simpa [U] using frontier_component_subset_range r hx
  apply Set.Subset.antisymm hsubset
  rintro y ⟨w, rfl⟩
  by_contra hwfront
  let cs := circleSphere
  let stereo := stereographic' 1 (cs w)
  let D : Set Circle := cs ⁻¹' stereo.source
  have hsource (z : Circle) : z ∈ D ↔ z ≠ w := by
    change cs z ∈ stereo.source ↔ z ≠ w
    rw [stereographic'_source]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff,
      cs.injective.eq_iff]
  let eSource : D ≃ₜ stereo.source :=
    cs.subtype fun _ ↦ Iff.rfl
  let eTarget :
      stereo.target ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.setCongr (stereographic'_target (cs w))).trans
      (Homeomorph.Set.univ _)
  let e : D ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    eSource.trans <| stereo.toHomeomorphSourceTarget.trans eTarget
  letI : ContractibleSpace D := e.contractibleSpace
  letI : SimplyConnectedSpace D :=
    SimplyConnectedSpace.ofContractible D
  letI : LocallyPathConnectedSpace D :=
    e.isOpenEmbedding.locallyPathConnectedSpace
  let z₀ : D := e.symm 0
  let g : C(D, ℂ) :=
    ⟨fun z ↦ r z.1 - x,
      (r.continuous.comp continuous_subtype_val).sub
        continuous_const⟩
  have hg0 (z : D) : g z ≠ 0 := by
    intro hz
    apply hx
    exact ⟨z.1, sub_eq_zero.mp hz⟩
  obtain ⟨L, hL, _hLuniq⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
      (a₀ := z₀) (e₀ := Complex.log (g z₀))
      (Complex.exp_log (hg0 z₀)) (fun z ↦ hg0 z)
  have hLexp (z : D) : Complex.exp (L z) = g z :=
    congrFun hL.2 z
  let er : Circle ≃ₜ Set.range r :=
    (r.continuous.isClosedEmbedding hinj).toIsEmbedding.toHomeomorph
  let pre (z : frontier U) : Circle :=
    er.symm ⟨z.1, hsubset z.2⟩
  have hrpre (z : frontier U) : r (pre z) = z.1 := by
    exact
      congrArg Subtype.val
        (er.apply_symm_apply ⟨z.1, hsubset z.2⟩)
  have hpre_ne (z : frontier U) : pre z ≠ w := by
    intro h
    apply hwfront
    have hz : r w = z.1 := by
      rw [← h]
      exact hrpre z
    exact hz ▸ z.2
  have hpre_cont : Continuous pre := by
    exact er.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun z ↦ hsubset z.2)
  let preD (z : frontier U) : D :=
    ⟨pre z, by
      exact (hsource (pre z)).2 (hpre_ne z)⟩
  have hpreD_cont : Continuous preD :=
    hpre_cont.subtype_mk fun z ↦ by
      exact (hsource (pre z)).2 (hpre_ne z)
  let l : C(frontier U, ℂ) :=
    L.comp ⟨preD, hpreD_cont⟩
  have hlexp (z : frontier U) :
      Complex.exp (l z) = z.1 - x := by
    rw [show l z = L (preD z) by rfl, hLexp]
    change r (pre z) - x = z.1 - x
    rw [hrpre]
  obtain ⟨Lext, hLext⟩ :=
    l.exists_extension isClosed_frontier.isClosedEmbedding_subtypeVal
  have hUopen : IsOpen U := by
    exact
      (isCompact_range r.continuous).isClosed.isOpen_compl.connectedComponentIn
  apply no_nonzero_extension_over_bounded_open
    U hUopen (by simpa [U] using hxb) x
    (mem_connectedComponentIn hx) 1 one_ne_zero
    (fun z ↦ Complex.exp (Lext z))
  · exact Lext.continuous.cexp.continuousOn
  · intro z _hz
    exact Complex.exp_ne_zero _
  · intro z hz
    have hLextz :
        Lext z = l ⟨z, hz⟩ := by
      exact DFunLike.congr_fun hLext ⟨z, hz⟩
    rw [hLextz, hlexp]
    simp

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The complex Jordan curve obtained from a Euclidean Jordan curve by the
fixed linear isometry and the fixed parametrization equivalence. -/
def complexCurve
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) : C(Circle, ℂ) :=
  ⟨fun z ↦ Submission.Transport.planeEquiv
      (r (Submission.Transport.sphereEquiv.symm z)),
    Submission.Transport.planeEquiv.continuous.comp
      (hcont.comp Submission.Transport.sphereEquiv.symm.continuous)⟩

lemma complexCurve_injective
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r) :
    Function.Injective (complexCurve r hcont) := by
  intro z w hzw
  apply Submission.Transport.sphereEquiv.symm.injective
  apply hinj
  exact Submission.Transport.planeEquiv.injective hzw

lemma image_range_complexCurve
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) :
    Submission.Transport.planeEquiv.toHomeomorph '' Set.range r =
      Set.range (complexCurve r hcont) := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    exact
      ⟨Submission.Transport.sphereEquiv z, by
        simp [complexCurve]⟩
  · rintro ⟨z, rfl⟩
    exact
      ⟨r (Submission.Transport.sphereEquiv.symm z),
        ⟨Submission.Transport.sphereEquiv.symm z, rfl⟩,
        by simp [complexCurve]⟩

lemma image_compl_range_complexCurve
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) :
    Submission.Transport.planeEquiv.toHomeomorph '' (Set.range r)ᶜ =
      (Set.range (complexCurve r hcont))ᶜ := by
  rw [Homeomorph.image_compl, image_range_complexCurve r hcont]

lemma image_connectedComponentIn_compl_range
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) {x : Plane} (hx : x ∈ (Set.range r)ᶜ) :
    Submission.Transport.planeEquiv.toHomeomorph ''
        connectedComponentIn (Set.range r)ᶜ x =
      connectedComponentIn (Set.range (complexCurve r hcont))ᶜ
        (Submission.Transport.planeEquiv x) := by
  calc
    Submission.Transport.planeEquiv.toHomeomorph ''
          connectedComponentIn (Set.range r)ᶜ x =
        connectedComponentIn
          (Submission.Transport.planeEquiv.toHomeomorph ''
            (Set.range r)ᶜ)
          (Submission.Transport.planeEquiv x) :=
      Homeomorph.image_connectedComponentIn
        Submission.Transport.planeEquiv.toHomeomorph hx
    _ = connectedComponentIn (Set.range (complexCurve r hcont))ᶜ
          (Submission.Transport.planeEquiv x) := by
      rw [image_compl_range_complexCurve r hcont]

/-- The boundary of a bounded complementary component of a Euclidean
Jordan curve is the whole curve. -/
theorem frontier_bounded_component_eq_range_euclidean
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {x : Plane} (hx : x ∈ (Set.range r)ᶜ)
    (hxb :
      Bornology.IsBounded
        (connectedComponentIn (Set.range r)ᶜ x)) :
    frontier (connectedComponentIn (Set.range r)ᶜ x) =
      Set.range r := by
  let ec := Submission.Transport.planeEquiv.toHomeomorph
  let rc := complexCurve r hcont
  have hxc :
      Submission.Transport.planeEquiv x ∈ (Set.range rc)ᶜ := by
    rw [← image_compl_range_complexCurve r hcont]
    exact ⟨x, hx, rfl⟩
  have hcomponent :
      ec '' connectedComponentIn (Set.range r)ᶜ x =
        connectedComponentIn (Set.range rc)ᶜ
          (Submission.Transport.planeEquiv x) := by
    simpa [ec, rc] using
      image_connectedComponentIn_compl_range r hcont hx
  have hbounded :
      Bornology.IsBounded
        (connectedComponentIn (Set.range rc)ᶜ
          (Submission.Transport.planeEquiv x)) := by
    rw [← hcomponent]
    exact Submission.Transport.planeEquiv.lipschitz.isBounded_image hxb
  have hfront :=
    frontier_bounded_component_eq_range rc
      (complexCurve_injective r hcont hinj) hxc hbounded
  apply ec.injective.image_injective
  calc
    ec '' frontier (connectedComponentIn (Set.range r)ᶜ x) =
        frontier
          (ec '' connectedComponentIn (Set.range r)ᶜ x) :=
      ec.image_frontier _
    _ = frontier
          (connectedComponentIn (Set.range rc)ᶜ
            (Submission.Transport.planeEquiv x)) := by
      rw [hcomponent]
    _ = Set.range rc := hfront
    _ = ec '' Set.range r := by
      simpa [ec, rc] using (image_range_complexCurve r hcont).symm

/-- A Euclidean Jordan curve has only one bounded complementary
component. -/
theorem bounded_components_eq_euclidean
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {x y : Plane}
    (hx : x ∈ (Set.range r)ᶜ) (hy : y ∈ (Set.range r)ᶜ)
    (hxb :
      Bornology.IsBounded
        (connectedComponentIn (Set.range r)ᶜ x))
    (hyb :
      Bornology.IsBounded
        (connectedComponentIn (Set.range r)ᶜ y)) :
    connectedComponentIn (Set.range r)ᶜ x =
      connectedComponentIn (Set.range r)ᶜ y := by
  let ec := Submission.Transport.planeEquiv.toHomeomorph
  let rc := complexCurve r hcont
  have hxc :
      Submission.Transport.planeEquiv x ∈ (Set.range rc)ᶜ := by
    rw [← image_compl_range_complexCurve r hcont]
    exact ⟨x, hx, rfl⟩
  have hyc :
      Submission.Transport.planeEquiv y ∈ (Set.range rc)ᶜ := by
    rw [← image_compl_range_complexCurve r hcont]
    exact ⟨y, hy, rfl⟩
  have hxcomponent :
      ec '' connectedComponentIn (Set.range r)ᶜ x =
        connectedComponentIn (Set.range rc)ᶜ
          (Submission.Transport.planeEquiv x) := by
    simpa [ec, rc] using
      image_connectedComponentIn_compl_range r hcont hx
  have hycomponent :
      ec '' connectedComponentIn (Set.range r)ᶜ y =
        connectedComponentIn (Set.range rc)ᶜ
          (Submission.Transport.planeEquiv y) := by
    simpa [ec, rc] using
      image_connectedComponentIn_compl_range r hcont hy
  have hxbc :
      Bornology.IsBounded
        (connectedComponentIn (Set.range rc)ᶜ
          (Submission.Transport.planeEquiv x)) := by
    rw [← hxcomponent]
    exact Submission.Transport.planeEquiv.lipschitz.isBounded_image hxb
  have hybc :
      Bornology.IsBounded
        (connectedComponentIn (Set.range rc)ᶜ
          (Submission.Transport.planeEquiv y)) := by
    rw [← hycomponent]
    exact Submission.Transport.planeEquiv.lipschitz.isBounded_image hyb
  have hcomplex :=
    Submission.Components.bounded_components_eq rc
      (complexCurve_injective r hcont hinj) hxc hyc hxbc hybc
  apply ec.injective.image_injective
  rw [hxcomponent, hycomponent, hcomplex]

/-- Once a point on the bounded side is chosen, the bounded side is its
whole complementary component. -/
theorem boundedSide_eq_connectedComponentIn
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {x : Plane}
    (hx :
      x ∈ Submission.JordanSignedDistance.boundedSide (Set.range r)) :
    Submission.JordanSignedDistance.boundedSide (Set.range r) =
      connectedComponentIn (Set.range r)ᶜ x := by
  ext y
  constructor
  · intro hy
    have hyself :
        y ∈ connectedComponentIn (Set.range r)ᶜ y :=
      mem_connectedComponentIn hy.1
    rw [bounded_components_eq_euclidean
      r hcont hinj hy.1 hx.1 hy.2 hx.2] at hyself
    exact hyself
  · intro hy
    refine
      ⟨connectedComponentIn_subset (Set.range r)ᶜ x hy, ?_⟩
    rw [← connectedComponentIn_eq hy]
    exact hx.2

/-- The frontier of the bounded side selected by `signedDistance` is
exactly the Jordan curve. -/
theorem frontier_boundedSide_eq_range
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r) :
    frontier
        (Submission.JordanSignedDistance.boundedSide (Set.range r)) =
      Set.range r := by
  obtain ⟨x, hx⟩ :=
    Submission.JordanSignedDistance.boundedSide_nonempty r hcont hinj
  have hside :
      Submission.JordanSignedDistance.boundedSide (Set.range r) =
        connectedComponentIn (Set.range r)ᶜ x := by
    ext y
    constructor
    · intro hy
      have heq :=
        bounded_components_eq_euclidean r hcont hinj
          hx.1 hy.1 hx.2 hy.2
      rw [heq]
      exact mem_connectedComponentIn hy.1
    · intro hy
      refine
        ⟨connectedComponentIn_subset (Set.range r)ᶜ x hy, ?_⟩
      rw [← connectedComponentIn_eq hy]
      exact hx.2
  rw [hside]
  exact
    frontier_bounded_component_eq_range_euclidean
      r hcont hinj hx.1 hx.2

/-- The bounded complementary side of a Euclidean Jordan curve is path
connected. -/
theorem isPathConnected_boundedSide
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r) :
    IsPathConnected
      (Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  obtain ⟨x, hx⟩ :=
    Submission.JordanSignedDistance.boundedSide_nonempty r hcont hinj
  rw [boundedSide_eq_connectedComponentIn r hcont hinj hx]
  have hopen :
      IsOpen (connectedComponentIn (Set.range r)ᶜ x) :=
    ((Submission.JordanSignedDistance.range_isClosed r hcont).isOpen_compl).connectedComponentIn
  apply hopen.isConnected_iff_isPathConnected.mp
  exact
    ⟨⟨x, mem_connectedComponentIn hx.1⟩,
      isPreconnected_connectedComponentIn⟩

/-- The unbounded complementary side of a Euclidean Jordan curve. -/
def unboundedSide
    (r : Metric.sphere (0 : Plane) 1 → Plane) : Set Plane :=
  {x | x ∈ (Set.range r)ᶜ ∧
    ¬Bornology.IsBounded
      (connectedComponentIn (Set.range r)ᶜ x)}

/-- The unbounded side is nonempty. -/
theorem unboundedSide_nonempty
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) :
    (unboundedSide r).Nonempty := by
  obtain ⟨x, hx, hxb⟩ :=
    Submission.Helpers.exists_not_isBounded_connectedComponentIn_compl_range
      Submission.Helpers.one_lt_rank_euclideanSpace_fin_two r hcont
  exact ⟨x, hx, hxb⟩

/-- Membership in the unbounded side is exactly positivity of the signed
distance. -/
theorem signedDistance_pos_iff_mem_unboundedSide
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (x : Plane) :
    0 < Submission.JordanSignedDistance.signedDistance r x ↔
      x ∈ unboundedSide r := by
  rw [Submission.JordanSignedDistance.signedDistance_pos_iff
    r hcont x]
  constructor
  · rintro ⟨hnotBounded, hnotRange⟩
    refine ⟨hnotRange, ?_⟩
    intro hcomponent
    exact hnotBounded ⟨hnotRange, hcomponent⟩
  · rintro ⟨hnotRange, hcomponent⟩
    refine ⟨?_, hnotRange⟩
    intro hbounded
    exact hcomponent hbounded.2

/-- Once a point on the unbounded side is chosen, that side is its whole
complementary component. -/
theorem unboundedSide_eq_connectedComponentIn
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r)
    {x : Plane} (hx : x ∈ unboundedSide r) :
    unboundedSide r =
      connectedComponentIn (Set.range r)ᶜ x := by
  ext y
  constructor
  · intro hy
    have hyself :
        y ∈ connectedComponentIn (Set.range r)ᶜ y :=
      mem_connectedComponentIn hy.1
    rw [Submission.Helpers.connectedComponentIn_eq_of_not_isBounded
      Submission.Helpers.one_lt_rank_euclideanSpace_fin_two
      r hcont hy.2 hx.2] at hyself
    exact hyself
  · intro hy
    refine
      ⟨connectedComponentIn_subset (Set.range r)ᶜ x hy, ?_⟩
    rw [← connectedComponentIn_eq hy]
    exact hx.2

/-- Two points off a Euclidean Jordan curve lie in the same complementary
component exactly when they have the same bounded-side status. -/
theorem connectedComponentIn_eq_iff_boundedSide
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {x y : Plane}
    (hx : x ∈ (Set.range r)ᶜ) (hy : y ∈ (Set.range r)ᶜ) :
    connectedComponentIn (Set.range r)ᶜ x =
        connectedComponentIn (Set.range r)ᶜ y ↔
      (x ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        y ∈ Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  constructor
  · intro hcomponent
    constructor
    · intro hxb
      exact ⟨hy, hcomponent ▸ hxb.2⟩
    · intro hyb
      exact ⟨hx, hcomponent.symm ▸ hyb.2⟩
  · intro hside
    by_cases hxb :
        x ∈ Submission.JordanSignedDistance.boundedSide (Set.range r)
    · have hyb :
          y ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) :=
        hside.mp hxb
      exact bounded_components_eq_euclidean
        r hcont hinj hx hy hxb.2 hyb.2
    · have hyb :
          y ∉ Submission.JordanSignedDistance.boundedSide (Set.range r) :=
        fun hyb => hxb (hside.mpr hyb)
      exact
        Submission.Helpers.connectedComponentIn_eq_of_not_isBounded
          Submission.Helpers.one_lt_rank_euclideanSpace_fin_two
          r hcont
          (fun hbounded => hxb ⟨hx, hbounded⟩)
          (fun hbounded => hyb ⟨hy, hbounded⟩)

/-- The unbounded complementary side of a Euclidean Jordan curve is path
connected. -/
theorem isPathConnected_unboundedSide
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) :
    IsPathConnected (unboundedSide r) := by
  obtain ⟨x, hx⟩ := unboundedSide_nonempty r hcont
  rw [unboundedSide_eq_connectedComponentIn r hcont hx]
  have hopen :
      IsOpen (connectedComponentIn (Set.range r)ᶜ x) :=
    ((Submission.JordanSignedDistance.range_isClosed r hcont).isOpen_compl).connectedComponentIn
  apply hopen.isConnected_iff_isPathConnected.mp
  exact
    ⟨⟨x, mem_connectedComponentIn hx.1⟩,
      isPreconnected_connectedComponentIn⟩

/-- Every neighborhood of a point on a Jordan curve meets its bounded
side. -/
theorem exists_boundedSide_mem_of_mem_range
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {x : Plane} (hx : x ∈ Set.range r)
    {U : Set Plane} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y ∈ U,
      y ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  have hxfront :
      x ∈ frontier
        (Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
    rw [frontier_boundedSide_eq_range r hcont hinj]
    exact hx
  rw [frontier_eq_closure_inter_closure] at hxfront
  obtain ⟨y, hyU, hySide⟩ :=
    _root_.mem_closure_iff.mp hxfront.1 U hU hxU
  exact ⟨y, hyU, hySide⟩

/-- Every neighborhood of a point on a Jordan curve also meets the
complement of its bounded side. -/
theorem exists_not_boundedSide_mem_of_mem_range
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {x : Plane} (hx : x ∈ Set.range r)
    {U : Set Plane} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y ∈ U,
      y ∉ Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  have hxfront :
      x ∈ frontier
        (Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
    rw [frontier_boundedSide_eq_range r hcont hinj]
    exact hx
  rw [frontier_eq_closure_inter_closure] at hxfront
  obtain ⟨y, hyU, hyNotSide⟩ :=
    _root_.mem_closure_iff.mp hxfront.2 U hU hxU
  exact ⟨y, hyU, hyNotSide⟩

end

end Submission.JordanFrontier
