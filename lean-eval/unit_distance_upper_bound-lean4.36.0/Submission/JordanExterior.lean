import Submission.JordanFrontier

namespace Submission.JordanExterior

open Function Metric Set
open Submission.Winding

noncomputable section

private theorem isPathConnected_ball_sdiff_center
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : 1 < Module.rank ℝ E) (p : E) {R : ℝ} (hR : 0 < R) :
    IsPathConnected (Metric.ball p R \ {p}) := by
  let e : E ≃ₜ Metric.ball p R :=
    Homeomorph.unitBall.trans
      (OpenPartialHomeomorph.unitBallBall p R hR).toHomeomorphSourceTarget
  have he0 : ((e 0 : Metric.ball p R) : E) = p := by
    change R • ((Homeomorph.unitBall 0 : Metric.ball (0 : E) 1) : E) + p = p
    simp
  have hpath : IsPathConnected (({0}ᶜ : Set E)) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  have himage :
      (fun y : E ↦ ((e y : Metric.ball p R) : E)) '' ({0}ᶜ : Set E) =
        Metric.ball p R \ {p} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(e y).2, ?_⟩
      intro hcenter
      have heq : e y = e 0 := Subtype.ext (hcenter.trans he0.symm)
      exact hy (e.injective heq)
    · rintro ⟨hzball, hzcenter⟩
      let y : E := e.symm ⟨z, hzball⟩
      have hey : e y = ⟨z, hzball⟩ := e.apply_symm_apply _
      refine ⟨y, ?_, congrArg Subtype.val hey⟩
      intro hyzero
      apply hzcenter
      rw [hyzero] at hey
      exact (congrArg Subtype.val hey).symm.trans he0
  rw [← himage]
  exact hpath.image'
    (continuous_subtype_val.comp e.continuous).continuousOn

/-- Removing one point from an open preconnected subset of a real space of
dimension at least two preserves preconnectedness. -/
theorem isPreconnected_sdiff_singleton_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : 1 < Module.rank ℝ E) {U : Set E}
    (hUOpen : IsOpen U) (hUPreconnected : IsPreconnected U) (p : E) :
    IsPreconnected (U \ {p}) := by
  by_cases hpU : p ∈ U
  · let V : Set E := U \ {p}
    have hVOpen : IsOpen V := hUOpen.sdiff isClosed_singleton
    obtain ⟨R, hR, hballU⟩ :=
      (Metric.isOpen_iff.mp hUOpen) p hpU
    let B : Set E := Metric.ball p R \ {p}
    have hBPath : IsPathConnected B :=
      isPathConnected_ball_sdiff_center hrank p hR
    have hBSubset : B ⊆ V := by
      rintro z ⟨hzBall, hzp⟩
      exact ⟨hballU hzBall, hzp⟩
    obtain ⟨b, hbB⟩ := hBPath.nonempty
    have hfrontier (x : E) (hxV : x ∈ V) :
        p ∈ closure (connectedComponentIn V x) := by
      by_contra hpClosure
      let C : Set E := connectedComponentIn V x
      have hCOpen : IsOpen C := hVOpen.connectedComponentIn
      have hCClosure : C ⊆ closure C := subset_closure
      have hCDisjoint : Disjoint C (closure C)ᶜ := by
        rw [Set.disjoint_left]
        intro z hzC hzClosure
        exact hzClosure (hCClosure hzC)
      have hUCover : U ⊆ C ∪ (closure C)ᶜ := by
        intro z hzU
        by_cases hzC : z ∈ C
        · exact Or.inl hzC
        · apply Or.inr
          rw [Set.mem_compl_iff]
          intro hzClosure
          have hzp : z = p := by
            by_contra hzp
            have hzV : z ∈ V := ⟨hzU, hzp⟩
            have hzComponent : z ∈ C := by
              have hDOpen : IsOpen (connectedComponentIn V z) :=
                hVOpen.connectedComponentIn
              have hzD : z ∈ connectedComponentIn V z :=
                mem_connectedComponentIn hzV
              obtain ⟨w, hwD, hwC⟩ :=
                (mem_closure_iff_nhds.mp hzClosure)
                  (connectedComponentIn V z) (hDOpen.mem_nhds hzD)
              have hCxw :
                  connectedComponentIn V x =
                    connectedComponentIn V w :=
                connectedComponentIn_eq hwC
              have hDzw :
                  connectedComponentIn V z =
                    connectedComponentIn V w :=
                connectedComponentIn_eq hwD
              change z ∈ connectedComponentIn V x
              rw [hCxw, ← hDzw]
              exact hzD
            exact hzC hzComponent
          exact hpClosure (hzp ▸ hzClosure)
      have hUCNonempty : (U ∩ C).Nonempty := by
        refine ⟨x, hxV.1, ?_⟩
        exact mem_connectedComponentIn hxV
      have hUC :=
        hUPreconnected.subset_left_of_subset_union
          hCOpen isClosed_closure.isOpen_compl hCDisjoint
          hUCover hUCNonempty
      have hpC : p ∈ C := hUC hpU
      exact (connectedComponentIn_subset V x hpC).2 rfl
    have hBMemComponent (x : E) (hxV : x ∈ V) :
        b ∈ connectedComponentIn V x := by
      obtain ⟨z, hzComponent, hpz⟩ :=
        (Metric.mem_closure_iff.mp (hfrontier x hxV)) R hR
      have hzB : z ∈ B := by
        refine ⟨?_, ?_⟩
        · simpa only [Metric.mem_ball, dist_comm] using hpz
        · intro hzp
          rw [Set.mem_singleton_iff] at hzp
          subst z
          exact (connectedComponentIn_subset V x hzComponent).2 rfl
      have hBComponent : B ⊆ connectedComponentIn V z :=
        hBPath.isConnected.isPreconnected.subset_connectedComponentIn
          hzB hBSubset
      have hcomponentEq :
          connectedComponentIn V x = connectedComponentIn V z :=
        connectedComponentIn_eq hzComponent
      rw [hcomponentEq]
      exact hBComponent hbB
    have hVSubset : V ⊆ connectedComponentIn V b := by
      intro x hxV
      have hbx := hBMemComponent x hxV
      have hxOwn : x ∈ connectedComponentIn V x :=
        mem_connectedComponentIn hxV
      rw [connectedComponentIn_eq hbx] at hxOwn
      exact hxOwn
    have hcomponent : connectedComponentIn V b = V :=
      Set.Subset.antisymm (connectedComponentIn_subset V b) hVSubset
    change IsPreconnected V
    rw [← hcomponent]
    exact isPreconnected_connectedComponentIn
  · simpa [Set.sdiff_singleton_eq_self hpU] using hUPreconnected

/-- The unbounded complementary component of a complex Jordan curve has
the whole curve as frontier.  Inversion about a point of the bounded
component turns it into the bounded component containing zero. -/
theorem frontier_unbounded_component_eq_range
    (r : C(Circle, ℂ)) (hinj : Function.Injective r) {x : ℂ}
    (hx : x ∈ (Set.range r)ᶜ)
    (hxb : ¬Bornology.IsBounded
      (connectedComponentIn (Set.range r)ᶜ x)) :
    frontier (connectedComponentIn (Set.range r)ᶜ x) =
      Set.range r := by
  apply Set.Subset.antisymm
    (Submission.Components.frontier_component_subset_range r hx)
  obtain ⟨c, hc, hcb⟩ :=
    Submission.Bounded.exists_isBounded_connectedComponentIn_compl_range
      r hinj
  let f : C(Circle, ℂ) := Submission.Winding.aroundMap r c
  have hf0 (z : Circle) : f z ≠ 0 :=
    Submission.Winding.aroundMap_ne_zero r hc z
  let ri : C(Circle, ℂ) :=
    Submission.Winding.zpowMap f hf0 (-1)
  have hri0 (z : Circle) : ri z ≠ 0 :=
    Submission.Winding.zpowMap_ne_zero f hf0 (-1) z
  have hriinj : Function.Injective ri := by
    intro z w hzw
    have hzw' : f z = f w := by
      have hinv := congrArg Inv.inv hzw
      simpa [ri, hf0 z, hf0 w] using hinv
    apply hinj
    simpa [f, Submission.Winding.aroundMap] using hzw'
  have hzeroCompl : (0 : ℂ) ∈ (Set.range ri)ᶜ := by
    rintro ⟨z, hz⟩
    exact hri0 z hz
  have hwindf : Submission.Winding.winding f hf0 ≠ 0 := by
    simpa [f, Submission.Winding.windingAround] using
      Submission.Components.windingAround_ne_zero_of_bounded_component
        r hinj hc hcb
  have hwindri : Submission.Winding.winding ri hri0 ≠ 0 := by
    have hw :=
      Submission.Winding.winding_zpow f hf0 (-1)
    rw [show Submission.Winding.winding ri hri0 =
        (-1 : ℤ) * Submission.Winding.winding f hf0 by
      simpa [ri] using hw]
    simpa using hwindf
  have hwindAroundZero :
      Submission.Winding.windingAround ri 0 hzeroCompl ≠ 0 := by
    have haround :
        Submission.Winding.aroundMap ri 0 = ri := by
      ext z
      simp [Submission.Winding.aroundMap]
    have hw :=
      Submission.Winding.winding_congr haround
        (Submission.Winding.aroundMap_ne_zero ri hzeroCompl)
        hri0
    rw [Submission.Winding.windingAround, hw]
    exact hwindri
  let W : Set ℂ :=
    connectedComponentIn (Set.range ri)ᶜ 0
  have hWbounded : Bornology.IsBounded W := by
    by_contra hW
    apply hwindAroundZero
    exact
      Submission.Existence.windingAround_eq_zero_of_not_isBounded_component
        ri hzeroCompl hW
  have hWfront : frontier W = Set.range ri := by
    exact
      Submission.JordanFrontier.frontier_bounded_component_eq_range
        ri hriinj hzeroCompl hWbounded
  have hWopen : IsOpen W :=
    (isCompact_range ri.continuous).isClosed.isOpen_compl.connectedComponentIn
  have hWpreconnected : IsPreconnected W :=
    isPreconnected_connectedComponentIn
  have hzeroW : (0 : ℂ) ∈ W :=
    mem_connectedComponentIn hzeroCompl
  let A : Set ℂ := W \ {0}
  have hApreconnected : IsPreconnected A := by
    apply isPreconnected_sdiff_singleton_of_isOpen
    · rw [Complex.rank_real_complex]
      norm_num
    · exact hWopen
    · exact hWpreconnected
  let g : ℂ → ℂ := fun z ↦ c + z⁻¹
  let V : Set ℂ := g '' A
  have hgcontinuous : ContinuousOn g A := by
    apply continuous_const.continuousOn.add
    apply continuousOn_inv₀.mono
    intro z hz
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff]
      using hz.2
  have hVpreconnected : IsPreconnected V :=
    hApreconnected.image g hgcontinuous
  have hVsubset : V ⊆ (Set.range r)ᶜ := by
    rintro _ ⟨z, hzA, rfl⟩
    rintro ⟨t, ht⟩
    have hz0 : z ≠ 0 := by
      simpa only [Set.mem_singleton_iff] using hzA.2
    have hinv : z⁻¹ = f t := by
      change z⁻¹ = r t - c
      dsimp [g] at ht
      rw [ht]
      ring
    have hzri : z = ri t := by
      calc
        z = (z⁻¹)⁻¹ := by simp
        _ = (f t)⁻¹ := congrArg Inv.inv hinv
        _ = ri t := by simp [ri]
    have hzCompl :
        z ∈ (Set.range ri)ᶜ :=
      connectedComponentIn_subset (Set.range ri)ᶜ 0 hzA.1
    exact hzCompl ⟨t, hzri.symm⟩
  have hVunbounded : ¬Bornology.IsBounded V := by
    intro hVbounded
    obtain ⟨C, hC⟩ :=
      (isBounded_iff_forall_norm_le (s := V)).mp hVbounded
    obtain ⟨δ, hδ, hballW⟩ :=
      Metric.isOpen_iff.mp hWopen 0 hzeroW
    let B : ℝ := |C| + ‖c‖ + δ⁻¹ + 1
    have hB : 0 < B := by
      dsimp [B]
      positivity
    have hδinvB : δ⁻¹ < B := by
      dsimp [B]
      linarith [abs_nonneg C, norm_nonneg c]
    have hBinvδ : B⁻¹ < δ :=
      (inv_lt_comm₀ hδ hB).mp hδinvB
    let z : ℂ := (B : ℂ)⁻¹
    have hz0 : z ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr hB.ne')
    have hzBall : z ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖(B : ℂ)⁻¹‖ < δ
      rw [norm_inv]
      simpa [abs_of_pos hB] using hBinvδ
    have hzA : z ∈ A := by
      refine ⟨hballW hzBall, ?_⟩
      simpa only [Set.mem_singleton_iff] using hz0
    have hvV : c + (B : ℂ) ∈ V := by
      refine ⟨z, hzA, ?_⟩
      simp [g, z]
    have hupper : ‖c + (B : ℂ)‖ ≤ C :=
      hC _ hvV
    have hBnorm : ‖(B : ℂ)‖ = B := by
      simp [abs_of_pos hB]
    have hlower : B - ‖c‖ ≤ ‖c + (B : ℂ)‖ := by
      calc
        B - ‖c‖ = ‖(B : ℂ)‖ - ‖-c‖ := by
          rw [hBnorm, norm_neg]
        _ ≤ ‖(B : ℂ) - (-c)‖ := norm_sub_norm_le _ _
        _ = ‖c + (B : ℂ)‖ := by
          congr 1
          ring
    have hCleAbs : C ≤ |C| := le_abs_self C
    have hδinvnonneg : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
    dsimp [B] at hlower
    linarith
  rintro p hp
  obtain ⟨zp, rfl⟩ := hp
  let q : ℂ := ri zp
  have hqRange : q ∈ Set.range ri := ⟨zp, rfl⟩
  have hq0 : q ≠ 0 := hri0 zp
  have hqClosure : q ∈ closure W := by
    have hqFront : q ∈ frontier W := by
      rw [hWfront]
      exact hqRange
    exact hqFront.1
  rw [frontier]
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hgAt : ContinuousAt g q := by
      apply continuous_const.continuousAt.add
      exact continuous_id.continuousAt.inv₀ hq0
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.continuousAt_iff.mp hgAt ε hε
    let ρ : ℝ := min δ (dist 0 q)
    have hρ : 0 < ρ :=
      lt_min hδ (dist_pos.mpr (Ne.symm hq0))
    obtain ⟨y', hyW, hqy'⟩ :=
      (Metric.mem_closure_iff.mp hqClosure) ρ hρ
    have hy'q : dist y' q < ρ := by
      simpa only [dist_comm] using hqy'
    have hy'0 : y' ≠ 0 := by
      intro hy'zero
      subst y'
      exact
        (not_lt_of_ge (min_le_right δ (dist 0 q))) hy'q
    have hy'A : y' ∈ A := by
      refine ⟨hyW, ?_⟩
      simpa only [Set.mem_singleton_iff] using hy'0
    let y : ℂ := g y'
    have hyV : y ∈ V := ⟨y', hy'A, rfl⟩
    have hyCompl : y ∈ (Set.range r)ᶜ :=
      hVsubset hyV
    have hyComponentUnbounded :
        ¬Bornology.IsBounded
          (connectedComponentIn (Set.range r)ᶜ y) := by
      intro hyBounded
      apply hVunbounded
      exact hyBounded.subset
        (hVpreconnected.subset_connectedComponentIn
          hyV hVsubset)
    have hcomponent :
        connectedComponentIn (Set.range r)ᶜ y =
          connectedComponentIn (Set.range r)ᶜ x := by
      exact
        Submission.Helpers.connectedComponentIn_eq_of_not_isBounded
          (E := ℂ)
          (by
            rw [Complex.rank_real_complex]
            norm_num)
          r r.continuous hyComponentUnbounded hxb
    have hyTarget :
        y ∈ connectedComponentIn (Set.range r)ᶜ x := by
      rw [← hcomponent]
      exact mem_connectedComponentIn hyCompl
    refine ⟨y, hyTarget, ?_⟩
    have hy'qδ : dist y' q < δ :=
      hy'q.trans_le (min_le_left δ (dist 0 q))
    have hgy : dist (g y') (g q) < ε :=
      hclose hy'qδ
    have hgq : g q = r zp := by
      simp [g, q, ri, f]
    simpa only [y, hgq, dist_comm] using hgy
  · intro hpInterior
    have hpComponent :
        r zp ∈ connectedComponentIn (Set.range r)ᶜ x :=
      interior_subset hpInterior
    have hpCompl :
        r zp ∈ (Set.range r)ᶜ :=
      connectedComponentIn_subset (Set.range r)ᶜ x hpComponent
    exact hpCompl ⟨zp, rfl⟩

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Euclidean-plane form of
`frontier_unbounded_component_eq_range`. -/
theorem frontier_unbounded_component_eq_range_euclidean
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {x : Plane}
    (hx : x ∈ (Set.range r)ᶜ)
    (hxb : ¬Bornology.IsBounded
      (connectedComponentIn (Set.range r)ᶜ x)) :
    frontier (connectedComponentIn (Set.range r)ᶜ x) =
      Set.range r := by
  let e : Plane ≃ₜ ℂ :=
    Submission.Transport.planeEquiv.toHomeomorph
  let rc : C(Circle, ℂ) :=
    ⟨fun z ↦ Submission.Transport.planeEquiv
        (r (Submission.Transport.sphereEquiv.symm z)),
      Submission.Transport.planeEquiv.continuous.comp
        (hcont.comp
          Submission.Transport.sphereEquiv.symm.continuous)⟩
  have hrcinj : Function.Injective rc := by
    intro z w hzw
    apply Submission.Transport.sphereEquiv.symm.injective
    apply hinj
    exact Submission.Transport.planeEquiv.injective hzw
  have hrange : e '' Set.range r = Set.range rc := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact
        ⟨Submission.Transport.sphereEquiv z, by
          simp [rc, e]⟩
    · rintro ⟨z, rfl⟩
      exact
        ⟨r (Submission.Transport.sphereEquiv.symm z),
          ⟨Submission.Transport.sphereEquiv.symm z, rfl⟩,
          by simp [rc, e]⟩
  have hxc : e x ∈ (Set.range rc)ᶜ := by
    intro hxr
    rw [← hrange] at hxr
    obtain ⟨y, hyr, hyx⟩ := hxr
    have hyxeq : y = x := e.injective hyx
    exact hx (hyxeq ▸ hyr)
  have hcompl :
      e '' (Set.range r)ᶜ = (Set.range rc)ᶜ := by
    rw [e.image_compl, hrange]
  have hcomponent :
      e '' connectedComponentIn (Set.range r)ᶜ x =
        connectedComponentIn (Set.range rc)ᶜ (e x) := by
    calc
      e '' connectedComponentIn (Set.range r)ᶜ x =
          connectedComponentIn (e '' (Set.range r)ᶜ) (e x) :=
        e.image_connectedComponentIn hx
      _ = connectedComponentIn (Set.range rc)ᶜ (e x) := by
        rw [hcompl]
  have hxcb : ¬Bornology.IsBounded
      (connectedComponentIn (Set.range rc)ᶜ (e x)) := by
    intro hbounded
    apply hxb
    have himage :
        e.symm ''
            connectedComponentIn (Set.range rc)ᶜ (e x) =
          connectedComponentIn (Set.range r)ᶜ x := by
      rw [← hcomponent, Set.image_image]
      simp
    rw [← himage]
    exact
      Submission.Transport.planeEquiv.symm.isometry.lipschitz.isBounded_image
        hbounded
  have hcfront :
      frontier
          (connectedComponentIn (Set.range rc)ᶜ (e x)) =
        Set.range rc :=
    frontier_unbounded_component_eq_range
      rc hrcinj hxc hxcb
  apply Set.image_injective.mpr e.injective
  calc
    e '' frontier (connectedComponentIn (Set.range r)ᶜ x) =
        frontier
          (e '' connectedComponentIn (Set.range r)ᶜ x) :=
      e.image_frontier _
    _ = frontier
          (connectedComponentIn (Set.range rc)ᶜ (e x)) := by
      rw [hcomponent]
    _ = Set.range rc := hcfront
    _ = e '' Set.range r := hrange.symm

/-- The unbounded side of a Euclidean Jordan curve has the whole curve as
frontier. -/
theorem frontier_unboundedSide_eq_range
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r) :
    frontier (Submission.JordanFrontier.unboundedSide r) =
      Set.range r := by
  obtain ⟨x, hx⟩ :=
    Submission.JordanFrontier.unboundedSide_nonempty r hcont
  rw [Submission.JordanFrontier.unboundedSide_eq_connectedComponentIn
    r hcont hx]
  exact
    frontier_unbounded_component_eq_range_euclidean
      r hcont hinj hx.1 hx.2

end

end Submission.JordanExterior
