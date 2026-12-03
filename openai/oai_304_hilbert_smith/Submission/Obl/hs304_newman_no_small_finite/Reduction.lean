import Submission.Obl.hs304_newman_no_small_finite.Control
import Submission.Obl.hs304_newman_no_small_finite.Euclidean
import Submission.Seed.HSPort.hs_localize.Localize

namespace Submission.Obl.hs304_newman_no_small_finite

open Set Filter Topology Function Metric

/-- The quantitative local form needed for the topological-group reduction. -/
def SmallOrbitRigidity (n : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (A : Set (EuclideanSpace ℝ (Fin n))), IsOpen A → closedBall 0 1 ⊆ A →
    ∀ (g : A ≃ₜ A) (q : ℕ), q.Prime → (g : A → A)^[q] = id →
    (∀ x : A, x.val ∈ closedBall 0 1 → ∀ i : ℕ,
      dist ((g : A → A)^[i] x).val x.val < ε) →
    ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, g x = x

/-- A uniform local Newman estimate excludes small finite subgroups of every
faithful continuous action on a connected manifold. -/
theorem no_small_finite_of_small_orbit_rigidity
    (n : ℕ) (hn : 1 ≤ n) (hsmall : SmallOrbitRigidity n)
    {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M] :
    ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, Finite H → (H : Set G) ⊆ U → H = ⊥ := by
  classical
  obtain ⟨ε, hε, hlocal⟩ := hsmall
  obtain ⟨m⟩ := (inferInstance : Nonempty M)
  obtain ⟨e, hmS, hem, he3⟩ :=
    Submission.Seed.HSPort.hs_localize.exists_normalized_chart
      (E := EuclideanSpace ℝ (Fin n)) m
  have hKT : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ e.target :=
    (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3)).trans he3
  let U : Set G := {a | ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    a • e.symm y ∈ e.source ∧ dist (e (a • e.symm y)) y < ε}
  have hU : U ∈ 𝓝 (1 : G) :=
    eventually_chart_control e (isCompact_closedBall _ _) hKT hε
  refine ⟨U, hU, ?_⟩
  intro H hH hHU
  let := hH
  by_contra hne
  let : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (Finite.one_lt_card (α := H)))
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) q hqdvd
  have hapow : a ^ q = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hapowG : (a : G) ^ q = 1 := congrArg (fun z : H => (z : G)) hapow
  let W := invariantChartDomain e H
  have hWo : IsOpen W := invariantChartDomain_isOpen e H
  have hWS : W ⊆ e.source := invariantChartDomain_subset_source e H
  let A := e '' W
  let c : W ≃ₜ A := e.homeomorphOfImageSubsetSource hWS rfl
  let gW := chartDomainHomeomorph e H a
  let g : A ≃ₜ A := c.symm.trans (gW.trans c)
  have hsc : Semiconj (Subtype.val : W → M) gW (fun x : M => (a : G) • x) := fun _ => rfl
  have hcg : Semiconj c gW g := by intro x; simp [g]
  have hgWperiod : (gW : W → W)^[q] = id := by
    funext x
    apply Subtype.ext
    simpa only [smul_iterate_apply, hapowG, one_smul, id_eq] using hsc.iterate_right q x
  have hgperiod : (g : A → A)^[q] = id := by
    funext x
    obtain ⟨z, rfl⟩ := c.surjective x
    rw [← hcg.iterate_right q z, hgWperiod]
    rfl
  have hAball : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ A := by
    intro y hy
    refine ⟨e.symm y, ?_, e.right_inv (hKT hy)⟩
    intro b
    exact (hHU b.property y hy).1
  have hclose : ∀ x : A, x.val ∈ closedBall 0 1 → ∀ i : ℕ,
      dist ((g : A → A)^[i] x).val x.val < ε := by
    intro x hx i
    have hit := congrArg Subtype.val (hcg.iterate_right i (c.symm x))
    have hwi := hsc.iterate_right i (c.symm x)
    rw [smul_iterate_apply] at hwi
    have heq : ((g : A → A)^[i] x).val = e ((a : G) ^ i • e.symm x.val) := by
      rw [c.apply_symm_apply] at hit
      rw [← hit]
      change e (((gW : W → W)^[i] (c.symm x)).val) = _
      rw [hwi]
      rfl
    rw [heq]
    exact (hHU (H.pow_mem a.property i) x.val hx).2
  obtain ⟨B, hBo, hBne, hBfix⟩ := hlocal A
    (e.isOpen_image_of_subset_source hWo hWS) hAball g q hq hgperiod hclose
  have hpatch : ∃ B' : Set M, IsOpen B' ∧ B'.Nonempty ∧
      ∀ x ∈ B', (a : G) • x = x := by
    refine ⟨Subtype.val '' (c.symm '' B),
      hWo.isOpenEmbedding_subtypeVal.isOpenMap _ (c.symm.isOpenMap _ hBo),
      (hBne.image c.symm).image Subtype.val, ?_⟩
    rintro _ ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    have hfix : gW (c.symm y) = c.symm y := by
      apply c.injective
      rw [hcg, c.apply_symm_apply, hBfix y hy]
    exact congrArg Subtype.val hfix
  have hgMperiod : ((Homeomorph.smul (a : G) : M ≃ₜ M) : M → M)^[q] = id := by
    funext x
    change (fun x : M => (a : G) • x)^[q] x = x
    rw [smul_iterate_apply, hapowG, one_smul]
  have hall := periodic_manifold_identity n hn (Homeomorph.smul (a : G)) q hq.pos hgMperiod hpatch
  have haG : (a : G) = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := M)
    intro x
    exact (show (a : G) • x = x from hall x).trans (one_smul G x).symm
  have ha1 : a = 1 := Subtype.ext haG
  have : q = 1 := by simpa [ha1] using ha.symm
  exact hq.ne_one this

end Submission.Obl.hs304_newman_no_small_finite
