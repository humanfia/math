-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ConeAmbientExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/SimplexCornerExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/SimplexCornerChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.AmbientExtension
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphGluing
import Submission.DG.Topology.PiecewiseLinear.SimplexCornerFrontier
import Submission.DG.Topology.PiecewiseLinear.SimplexPush
import Submission.DG.Topology.PiecewiseLinear.SimplexAffine

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConeAmbientExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_extension_coneComplex_union_radial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) {p q : E} (hp : IsConeBase p L) (hq : IsConeBase q L)
    (hinter : (coneComplex hp).space ∩ (coneComplex hq).space = L.space)
    (hfrontier : frontier ((coneComplex hp).space ∪ (coneComplex hq).space) ⊆
      (coneComplex (hp.of_faces_subset hB)).space ∪ (coneComplex (hq.of_faces_subset hB)).space)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧
      h '' (coneComplex hp).space = (coneComplex hp).space ∧
      h '' (coneComplex hq).space = (coneComplex hq).space ∧
      EqOn h id ((coneComplex hp).space ∪ (coneComplex hq).space)ᶜ ∧
      h p = p ∧ h q = q ∧
      (∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        h (p + s • (z - p)) = p + s • (f z - p)) ∧
      (∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        h (q + s • (z - q)) = q + s • (f z - q)) := by
  have : Finite (coneComplex hp).faces := (coneComplex_faces_finite hp (Set.toFinite
      L.faces)).to_subtype
  have : Finite (coneComplex hq).faces := (coneComplex_faces_finite hq (Set.toFinite
      L.faces)).to_subtype
  have hP := isPolyhedron_space (coneComplex hp)
  have hQ := isPolyhedron_space (coneComplex hq)
  have hBL : B.space ⊆ L.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
    exact L.convexHull_subset_space (hB hs) hxs
  have hconeSubset {r : E} (hr : IsConeBase r L) :
      (coneComplex (hr.of_faces_subset hB)).space ⊆ (coneComplex hr).space := by
    intro x hx
    rcases (mem_coneComplex_space_iff (hr.of_faces_subset hB)).mp hx with
      rfl | ⟨z, hz, s, hs, hs', rfl⟩
    · exact apex_mem_coneComplex_space hr
    · exact (mem_coneComplex_space_iff hr).mpr (Or.inr ⟨z, hBL hz, s, hs, hs', rfl⟩)
  have hconeFixed {r : E} (hr : IsConeBase r L) {u : E → E} (hpoint : u r = r)
      (hrad : ∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        u (r + s • (z - r)) = r + s • (f z - r)) :
      EqOn u id (coneComplex (hr.of_faces_subset hB)).space := by
    intro x hx
    rcases (mem_coneComplex_space_iff (hr.of_faces_subset hB)).mp hx with
      rfl | ⟨z, hz, s, hs, hs', rfl⟩
    · exact hpoint
    · change u (r + s • (z - r)) = r + s • (z - r)
      rw [hrad z (hBL hz) s hs.le hs', hfix hz, id_eq]
  obtain ⟨gP, hgP, hgPf, hgp, hPrad⟩ := exists_isPLHomeomorphOn_coneComplex hp hp hf
  obtain ⟨gQ, hgQ, hgQf, hgq, hQrad⟩ := exists_isPLHomeomorphOn_coneComplex hq hq hf
  have hagree : EqOn gP gQ ((coneComplex hp).space ∩ (coneComplex hq).space) := by
    rw [hinter]
    exact hgPf.trans hgQf.symm
  have hsurj : SurjOn gP ((coneComplex hp).space ∩ (coneComplex hq).space)
      ((coneComplex hp).space ∩ (coneComplex hq).space) := by
    rw [hinter]
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hf.bijOn.surjOn hy
    exact ⟨x, hx, (hgPf hx).trans hxy⟩
  obtain ⟨g, hg, hgP', hgQ'⟩ :=
    exists_isPLHomeomorphOn_union_of_eqOn_inter hP hQ hgP hgQ hagree hsurj
  have hgfix : EqOn g id (frontier ((coneComplex hp).space ∪ (coneComplex hq).space)) := by
    intro x hx
    rcases hfrontier hx with hx | hx
    · exact (hgP' (hconeSubset hp hx)).trans (hconeFixed hp hgp hPrad hx)
    · exact (hgQ' (hconeSubset hq hx)).trans (hconeFixed hq hgq hQrad hx)
  obtain ⟨h, hh, hhg, hhfix⟩ := hg.exists_extension_of_eqOn_frontier (hP.union hQ) hgfix
  have hhP : EqOn h gP (coneComplex hp).space := (hhg.mono subset_union_left).trans hgP'
  have hhQ : EqOn h gQ (coneComplex hq).space := (hhg.mono subset_union_right).trans hgQ'
  exact ⟨h, hh, (hhP.mono (space_subset_coneComplex_space hp)).trans hgPf,
    hhP.image_eq.trans hgP.image_eq, hhQ.image_eq.trans hgQ.image_eq, hhfix,
    (hhP (apex_mem_coneComplex_space hp)).trans hgp,
    (hhQ (apex_mem_coneComplex_space hq)).trans hgq,
    fun z hz s hs hs' => (hhP (by
      by_cases hs0 : s = 0
      · simpa only [hs0, zero_smul, add_zero] using apex_mem_coneComplex_space hp
      · exact (mem_coneComplex_space_iff hp).mpr
          (Or.inr ⟨z, hz, s, lt_of_le_of_ne hs (Ne.symm hs0), hs', rfl⟩))).trans
        (hPrad z hz s hs hs'),
    fun z hz s hs hs' => (hhQ (by
      by_cases hs0 : s = 0
      · simpa only [hs0, zero_smul, add_zero] using apex_mem_coneComplex_space hq
      · exact (mem_coneComplex_space_iff hq).mpr
          (Or.inr ⟨z, hz, s, lt_of_le_of_ne hs (Ne.symm hs0), hs', rfl⟩))).trans
        (hQrad z hz s hs hs')⟩

theorem exists_isPLHomeomorphOn_extension_coneComplex_union
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) {p q : E} (hp : IsConeBase p L) (hq : IsConeBase q L)
    (hinter : (coneComplex hp).space ∩ (coneComplex hq).space = L.space)
    (hfrontier : frontier ((coneComplex hp).space ∪ (coneComplex hq).space) ⊆
      (coneComplex (hp.of_faces_subset hB)).space ∪ (coneComplex (hq.of_faces_subset hB)).space)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧
      h '' (coneComplex hp).space = (coneComplex hp).space ∧
      h '' (coneComplex hq).space = (coneComplex hq).space ∧
      EqOn h id ((coneComplex hp).space ∪ (coneComplex hq).space)ᶜ := by
  obtain ⟨h, hh, hhf, hhP, hhQ, hhfix, -⟩ :=
    exists_isPLHomeomorphOn_extension_coneComplex_union_radial hB hp hq hinter hfrontier hf hfix
  exact ⟨h, hh, hhf, hhP, hhQ, hhfix⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConeAmbientExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplexCornerExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isPLHomeomorphOn_extension_simplex_vertex_star_fixing_opposite_face
    [FiniteDimensional ℝ E] [DecidableEq E]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : 2 ≤ T.card)
    (hspan : affineSpan ℝ (T : Set E) = ⊤) {a : E} (ha : a ∈ T)
    {f : E → E} (hf : IsPLHomeomorphOn f (starComplex (simplexBoundary T hT) a).space
      (starComplex (simplexBoundary T hT) a).space)
    (hfix : EqOn f id
      (simplexBoundary (T.erase a) (affineIndependent_of_subset hT (Finset.erase_subset a
          T))).space)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      EqOn h f (starComplex (simplexBoundary T hT) a).space ∧
      EqOn h id (convexHull ℝ ((T.erase a : Finset E) : Set E)) ∧ EqOn h id Uᶜ := by
  have hfL : IsPLHomeomorphOn f (simplexAvoiding T hT {T.erase a}).space
      (simplexAvoiding T hT {T.erase a}).space := by
    rw [simplexAvoiding_erase_eq_starComplex T hT ha]
    exact hf
  have : Finite (simplexAvoiding T hT {T.erase a}).faces :=
    (simplexAvoiding_faces_finite T hT {T.erase a}).to_subtype
  obtain ⟨p, q, hpopen, -, hqind, haopen, hp, hq, hinter, hpT, hqinter, hNU⟩ :=
    exists_isConeBase_simplexAvoiding_in_neighborhood T hT hcard ha hU hTU
  have hfront := frontier_coneComplex_simplexAvoiding_union_subset T hT hcard hspan ha
    hpopen hp hq hqind haopen hqinter
  obtain ⟨h, hh, hhf, hhP, -, hhfix⟩ := exists_isPLHomeomorphOn_extension_coneComplex_union
    (simplexBoundary_erase_faces_subset_simplexAvoiding T hT a) hp hq hinter hfront hfL hfix
  have hmemP {x : E} (hx : x ∈ convexHull ℝ (T : Set E))
      (hxN : x ∈ (coneComplex hp).space ∪ (coneComplex hq).space) : x ∈ (coneComplex hp).space := by
    rcases hxN with hxP | hxQ
    · exact hxP
    · exact space_subset_coneComplex_space hp (hqinter ▸ ⟨hxQ, hx⟩)
  refine ⟨h, hh, ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      by_cases hxN : x ∈ (coneComplex hp).space ∪ (coneComplex hq).space
      · exact hpT (hhP ▸ ⟨x, hmemP hx hxN, rfl⟩)
      · rwa [hhfix hxN, id_eq]
    · intro y hy
      by_cases hyN : y ∈ (coneComplex hp).space ∪ (coneComplex hq).space
      · have hyP : y ∈ h '' (coneComplex hp).space := hhP.symm ▸ hmemP hy hyN
        obtain ⟨x, hx, hxy⟩ := hyP
        exact ⟨x, hpT hx, hxy⟩
      · exact ⟨y, hy, hhfix hyN⟩
  · rwa [simplexAvoiding_erase_eq_starComplex T hT ha] at hhf
  · intro x hx
    by_cases hxN : x ∈ (coneComplex hp).space ∪ (coneComplex hq).space
    · have hxC : x ∈ convexHull ℝ (T : Set E) :=
        convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset a T)) hx
      have hxB : x ∈ (simplexBoundary (T.erase a)
          (affineIndependent_of_subset hT (Finset.erase_subset a T))).space := by
        rw [← coneComplex_simplexAvoiding_inter_opposite_face T hT hcard ha hpopen hp]
        exact ⟨hmemP hxC hxN, hx⟩
      have hxL : x ∈ (simplexAvoiding T hT {T.erase a}).space := by
        obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hxB
        exact (simplexAvoiding T hT {T.erase a}).convexHull_subset_space
          (simplexBoundary_erase_faces_subset_simplexAvoiding T hT a hs) hxs
      exact (hhf hxL).trans (hfix hxB)
    · exact hhfix hxN
  · intro x hx
    exact hhfix (fun hxN => hx (hNU hxN))

theorem exists_isPLHomeomorphOn_extension_simplex_vertex_star [FiniteDimensional ℝ E] [DecidableEq
    E]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : 2 ≤ T.card)
    (hspan : affineSpan ℝ (T : Set E) = ⊤) {a : E} (ha : a ∈ T)
    {f : E → E} (hf : IsPLHomeomorphOn f (starComplex (simplexBoundary T hT) a).space
      (starComplex (simplexBoundary T hT) a).space)
    (hfix : EqOn f id
      (simplexBoundary (T.erase a) (affineIndependent_of_subset hT (Finset.erase_subset a
          T))).space)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      EqOn h f (starComplex (simplexBoundary T hT) a).space ∧ EqOn h id Uᶜ := by
  obtain ⟨h, hh, hC, hf', -, hU'⟩ :=
    exists_isPLHomeomorphOn_extension_simplex_vertex_star_fixing_opposite_face
      T hT hcard hspan ha hf hfix hU hTU
  exact ⟨h, hh, hC, hf', hU'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplexCornerExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplexCornerChart.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem simplexAvoiding_erase_eq_coneComplex [DecidableEq E]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) {a : E} (ha : a ∈ T)
    (hne : (T.erase a).Nonempty)
    (hB : IsConeBase a (simplexBoundary (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T)))) :
    simplexAvoiding T hT {T.erase a} = coneComplex hB := by
  have hB' : IsConeBase a (simplexAvoiding (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T)) {T.erase a}) := by
    rw [simplexAvoiding_singleton_self]
    exact hB
  have h := simplexAvoiding_singleton_eq_coneComplex hT ha (Finset.notMem_erase a T) hne hB'
  simpa only [simplexAvoiding_singleton_self] using h

open Classical in
theorem isPLHomeomorphOn_simplicialMap_simplex_vertex_star [FiniteDimensional ℝ E] [dE : DecidableEq
    E]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : 3 ≤ T.card)
    {a : E} (ha : a ∈ T) :
    IsPLHomeomorphOn
      (simplicialMap (starComplex (simplexBoundary T hT) a)
        (Function.update id a ((T.erase a).centroid ℝ id)))
      (starComplex (simplexBoundary T hT) a).space
      (convexHull ℝ ((T.erase a : Finset E) : Set E)) := by
  cases Subsingleton.elim dE (Classical.decEq E)
  let F := T.erase a
  let hF := affineIndependent_of_subset hT (Finset.erase_subset a T)
  let B := simplexBoundary F hF
  let c := F.centroid ℝ id
  let φ : E → E := Function.update id a c
  have hFcard : 2 ≤ F.card := by
    dsimp [F]
    rw [Finset.card_erase_of_mem ha]
    omega
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have haF : a ∉ F := Finset.notMem_erase a T
  have hind : AffineIndependent ℝ ((↑) : ↥(insert a F : Finset E) → E) := by
    dsimp [F]
    rw [Finset.insert_erase ha]
    exact hT
  let haB : IsConeBase a B := (isConeBase_simplexComplex F hF haF hind).of_faces_subset
    (simplexBoundary_faces_subset_simplexComplex F hF)
  have hc : c ∈ openSimplex F := centroid_mem_openSimplex hFne
  let hcB : IsConeBase c B := isConeBase_simplexBoundary hF hFcard hc
  have : Finite B.faces := (simplexBoundary_faces_finite F hF).to_subtype
  have hidpl : IsPiecewiseAffineOn (id : E → E) B.space :=
    (isPiecewiseAffineOn_id isOpen_univ).mono_of_isPolyhedron (isPolyhedron_space B) (subset_univ _)
  have hid : IsPLHomeomorphOn (id : E → E) B.space B.space :=
    ⟨bijOn_id _, hidpl, hidpl.congr fun _ hx => (bijOn_id B.space).invOn_invFunOn.1 hx⟩
  obtain ⟨g, hg, -, hga, hgrad⟩ := exists_isPLHomeomorphOn_coneComplex haB hcB hid
  have hφa : φ a = c := Function.update_self _ _ _
  have hφB : ∀ σ ∈ B.faces, ∀ v ∈ σ, φ v = id v := by
    intro σ hσ v hv
    exact Function.update_of_ne (ne_of_mem_of_not_mem hv (haB.notMem_face hσ)) _ _
  have hgφ : EqOn (simplicialMap (coneComplex haB) φ) g (coneComplex haB).space := by
    intro x hx
    rcases (mem_coneComplex_space_iff haB).mp hx with hxa | ⟨z, hz, r, hr, hr', rfl⟩
    · rw [hxa, hga, simplicialMap_coneComplex_apex haB hφa]
    · rw [hgrad z hz r hr.le hr']
      exact simplicialMap_coneComplex_eq_of_mem_space haB hφa
        (fun _ _ => ⟨AffineMap.id ℝ E, fun _ _ => rfl⟩) hφB hz hr.le hr'
  have hpl := hg.congr hgφ
  have hsource : starComplex (simplexBoundary T hT) a = coneComplex haB := by
    rw [← simplexAvoiding_erase_eq_starComplex T hT ha]
    exact simplexAvoiding_erase_eq_coneComplex T hT ha hFne haB
  have htarget : (coneComplex hcB).space = convexHull ℝ (F : Set E) :=
    coneComplex_simplexBoundary_space hF hFcard hc
  rw [← hsource, htarget] at hpl
  exact hpl

theorem eqOn_simplicialMap_simplex_vertex_star_boundary [DecidableEq E]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) {a : E} (ha : a ∈ T) :
    EqOn (simplicialMap (starComplex (simplexBoundary T hT) a)
      (Function.update id a ((T.erase a).centroid ℝ id))) id
      (simplexBoundary (T.erase a)
        (affineIndependent_of_subset hT (Finset.erase_subset a T))).space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (simplexBoundary (T.erase a) _).mem_space_iff.mp hx
  have hsL : s ∈ (starComplex (simplexBoundary T hT) a).faces := by
    rw [← simplexAvoiding_erase_eq_starComplex T hT ha]
    exact simplexBoundary_erase_faces_subset_simplexAvoiding T hT a hs
  rw [simplicialMap_eq_of_mem _ _ hsL hxs]
  change ∑ v ∈ s, weights s x v • Function.update id a ((T.erase a).centroid ℝ id) v = x
  rw [Finset.sum_congr rfl (fun v hv => by
    rw [Function.update_of_ne (Finset.mem_erase.mp (hs.1 hv)).1, id_eq])]
  exact sum_weights_smul hxs

theorem exists_isPLHomeomorphOn_simplex_vertex_star_conjugate [FiniteDimensional ℝ E]
    [DecidableEq E] (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : 3 ≤ T.card) (hspan : affineSpan ℝ (T : Set E) = ⊤) {a : E} (ha : a ∈ T)
    {f : E → E} (hf : IsPLHomeomorphOn f (convexHull ℝ ((T.erase a : Finset E) : Set E))
      (convexHull ℝ ((T.erase a : Finset E) : Set E)))
    (hfix : EqOn f id (simplexBoundary (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T))).space)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    let g := simplicialMap (starComplex (simplexBoundary T hT) a)
      (Function.update id a ((T.erase a).centroid ℝ id))
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      EqOn h (Function.invFunOn g (starComplex (simplexBoundary T hT) a).space ∘ f ∘ g)
        (starComplex (simplexBoundary T hT) a).space ∧ EqOn h id Uᶜ := by
  intro g
  have hg := isPLHomeomorphOn_simplicialMap_simplex_vertex_star T hT hcard ha
  have hgfix := eqOn_simplicialMap_simplex_vertex_star_boundary T hT ha
  have hBL : (simplexBoundary (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T))).space ⊆
      (starComplex (simplexBoundary T hT) a).space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := (simplexBoundary (T.erase a) _).mem_space_iff.mp hx
    rw [← simplexAvoiding_erase_eq_starComplex T hT ha]
    exact (simplexAvoiding T hT {T.erase a}).convexHull_subset_space
      (simplexBoundary_erase_faces_subset_simplexAvoiding T hT a hs) hxs
  have hconj := (hg.trans hf).trans hg.symm
  have hconjfix : EqOn
      (Function.invFunOn g (starComplex (simplexBoundary T hT) a).space ∘ f ∘ g) id
      (simplexBoundary (T.erase a)
        (affineIndependent_of_subset hT (Finset.erase_subset a T))).space := by
    intro x hx
    change Function.invFunOn g (starComplex (simplexBoundary T hT) a).space (f (g x)) = x
    have hgx : g x = x := hgfix hx
    rw [hgx, hfix hx, id_eq]
    have hinv : Function.invFunOn g (starComplex (simplexBoundary T hT) a).space (g x) = x :=
      hg.bijOn.invOn_invFunOn.1 (hBL hx)
    rwa [hgx] at hinv
  exact exists_isPLHomeomorphOn_extension_simplex_vertex_star T hT (by omega) hspan ha
    hconj hconjfix hU hTU

theorem exists_isPLHomeomorphOn_simplex_vertex_star_to_simplex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    {n : ℕ} (hTcard : T.card = n + 3) {a : E} (ha : a ∈ T)
    (S : Finset F) (hS : AffineIndependent ℝ ((↑) : S → F)) (hScard : S.card = n + 2) :
    ∃ f : E → F, IsPLHomeomorphOn f (starComplex (simplexBoundary T hT) a).space
      (convexHull ℝ (S : Set F)) ∧
      (∀ s ∈ (starComplex (simplexBoundary T hT) a).faces,
        ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) ∧
      f '' (simplexBoundary (T.erase a)
        (affineIndependent_of_subset hT (Finset.erase_subset a T))).space =
        (simplexBoundary S hS).space ∧
      f '' openStar (simplexBoundary T hT) a = openSimplex S := by
  let L := starComplex (simplexBoundary T hT) a
  let g := simplicialMap L (Function.update id a ((T.erase a).centroid ℝ id))
  have hFcard : (T.erase a).card = n + 2 := by
    rw [Finset.card_erase_of_mem ha, hTcard]
    omega
  have hg : IsPLHomeomorphOn g L.space (convexHull ℝ ((T.erase a : Finset E) : Set E)) :=
    isPLHomeomorphOn_simplicialMap_simplex_vertex_star T hT (by omega) ha
  obtain ⟨A, hA⟩ := exists_isPLHomeomorphOn_affine_of_card_eq
    (affineIndependent_of_subset hT (Finset.erase_subset a T)) hS (hFcard.trans hScard.symm)
  let B := (simplexBoundary (T.erase a)
    (affineIndependent_of_subset hT (Finset.erase_subset a T))).space
  have hfix := eqOn_simplicialMap_simplex_vertex_star_boundary T hT ha
  have hgB : g '' B = B := by rw [hfix.image_eq, image_id]
  have hboundary : (A ∘ g) '' B = (simplexBoundary S hS).space := by
    have himage := image_simplexBoundary_of_isPLHomeomorphOn
      (affineIndependent_of_subset hT (Finset.erase_subset a T)) hS hFcard hScard hA
    calc
      (A ∘ g) '' B = A '' (g '' B) := (image_image A g B).symm
      _ = A '' B := congrArg (Set.image A) hgB
      _ = _ := himage
  have hpl := hg.trans hA
  refine ⟨A ∘ g, hpl, ?_, hboundary, ?_⟩
  · intro s hs
    obtain ⟨C, hC⟩ := exists_affineMap_eqOn_simplicialMap L
      (Function.update id a ((T.erase a).centroid ℝ id)) hs
    exact ⟨A.comp C, fun x hx => congrArg A (hC hx)⟩
  · have hBL : B ⊆ L.space := by
      rw [show L = simplexAvoiding T hT {T.erase a} from
        (simplexAvoiding_erase_eq_starComplex T hT ha).symm]
      exact space_mono_of_faces_subset (simplexBoundary_erase_faces_subset_simplexAvoiding T hT a)
    rw [openStar_simplexBoundary_eq_sdiff_boundary T hT (by omega) ha,
      hpl.bijOn.injOn.image_sdiff_subset hBL, hpl.image_eq, hboundary,
      ← openSimplex_eq_sdiff_simplexBoundary S hS]

theorem exists_isPLHomeomorphOn_extension_simplex_vertex_star_of_chart {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : 2 ≤ T.card) (hspan : affineSpan ℝ (T : Set E) = ⊤) {a : E} (ha : a ∈ T)
    {f : E → F} {Q : Set F}
    (hf : IsPLHomeomorphOn f (starComplex (simplexBoundary T hT) a).space Q)
    {g : F → F} (hg : IsPLHomeomorphOn g Q Q)
    (hfix : ∀ x ∈ (simplexBoundary (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T))).space, g (f x) = f x)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      EqOn h (Function.invFunOn f (starComplex (simplexBoundary T hT) a).space ∘ g ∘ f)
        (starComplex (simplexBoundary T hT) a).space ∧
      EqOn h id (convexHull ℝ ((T.erase a : Finset E) : Set E)) ∧ EqOn h id Uᶜ ∧
      ∀ D : Set E, D ⊆ (simplexBoundary T hT).space →
        h '' D = Function.invFunOn f (starComplex (simplexBoundary T hT) a).space ''
          (g '' (f '' (D ∩ (starComplex (simplexBoundary T hT) a).space))) ∪
            (D \ (starComplex (simplexBoundary T hT) a).space) := by
  have hBL : (simplexBoundary (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T))).space ⊆
      (starComplex (simplexBoundary T hT) a).space := by
    rw [← simplexAvoiding_erase_eq_starComplex T hT ha]
    exact space_mono_of_faces_subset (simplexBoundary_erase_faces_subset_simplexAvoiding T hT a)
  have hconj := (hf.trans hg).trans hf.symm
  have hconjfix : EqOn
      (Function.invFunOn f (starComplex (simplexBoundary T hT) a).space ∘ g ∘ f) id
      (simplexBoundary (T.erase a)
        (affineIndependent_of_subset hT (Finset.erase_subset a T))).space := by
    intro x hx
    change Function.invFunOn f (starComplex (simplexBoundary T hT) a).space (g (f x)) = x
    rw [hfix x hx]
    exact hf.bijOn.invOn_invFunOn.1 (hBL hx)
  obtain ⟨h, hh, hC, hhf, hhF, hhU⟩ :=
    exists_isPLHomeomorphOn_extension_simplex_vertex_star_fixing_opposite_face
      T hT hcard hspan ha hconj hconjfix hU hTU
  refine ⟨h, hh, hC, hhf, hhF, hhU, ?_⟩
  intro D hD
  let L := (starComplex (simplexBoundary T hT) a).space
  have hleft : h '' (D ∩ L) = Function.invFunOn f L '' (g '' (f '' (D ∩ L))) := by
    rw [(hhf.mono inter_subset_right).image_eq]
    simp only [image_image, Function.comp_def, L]
  have hrightfix : EqOn h id (D \ L) := by
    intro x hx
    apply hhF
    have hxB := hD hx.1
    rw [simplexBoundary_space_eq_starComplex_union_opposite_face T hT hcard ha] at hxB
    exact hxB.resolve_left hx.2
  have hright : h '' (D \ L) = D \ L := by rw [hrightfix.image_eq, image_id]
  calc
    h '' D = h '' ((D ∩ L) ∪ (D \ L)) :=
      congrArg (Set.image h) (inter_union_sdiff D L).symm
    _ = _ := by rw [image_union, hleft, hright]

theorem exists_isPLHomeomorphOn_simplex_vertex_star_euclidean [FiniteDimensional ℝ E]
    [DecidableEq E] (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    {n : ℕ} (hTcard : T.card = n + 3) {a : E} (ha : a ∈ T) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (f : E → EuclideanSpace ℝ (Fin (n + 1))),
      AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin (n + 1))) ∧ S.card = n + 2 ∧
      IsPLHomeomorphOn f (starComplex (simplexBoundary T hT) a).space (convexHull ℝ (S : Set _)) ∧
      (∀ s ∈ (starComplex (simplexBoundary T hT) a).faces,
        ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)), EqOn f A (convexHull ℝ (s : Set E))) ∧
      f '' (simplexBoundary (T.erase a)
        (affineIndependent_of_subset hT (Finset.erase_subset a T))).space =
        frontier (convexHull ℝ (S : Set _)) ∧
      f '' openStar (simplexBoundary T hT) a = interior (convexHull ℝ (S : Set _)) := by
  obtain ⟨S, hS, hScard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := n) (by simp) (0 : EuclideanSpace ℝ (Fin (n + 1))) Filter.univ_mem
  obtain ⟨f, hf, hAff, hB, hopen⟩ :=
    exists_isPLHomeomorphOn_simplex_vertex_star_to_simplex T hT hTcard ha S hS hScard
  have hspan : affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
    have h := hS.affineSpan_eq_top_iff_card_eq_finrank_add_one
    rw [Subtype.range_coe] at h
    exact h.mpr (by simpa using hScard)
  have hfront : (simplexBoundary S hS).space = frontier (convexHull ℝ (S : Set _)) := by
    classical
    rw [simplexBoundary_space S hS (by omega), frontier_convexHull_eq_biUnion_erase S hS hspan]
  have hopenS : openSimplex S = interior (convexHull ℝ (S : Set _)) := by
    rw [openSimplex_eq_sdiff_simplexBoundary S hS, hfront,
      (S.finite_toSet.isCompact_convexHull ℝ).isClosed.frontier_eq]
    ext x
    constructor
    · rintro ⟨hx, hnot⟩
      by_contra hxi
      exact hnot ⟨hx, hxi⟩
    · intro hx
      exact ⟨interior_subset hx, fun h => h.2 hx⟩
  exact ⟨S, f, hS, hScard, hf, hAff, hB.trans hfront, hopen.trans hopenS⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplexCornerChart.lean ======
