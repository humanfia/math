-- Adapted from this LOT tree, o001, session x0012, commit e30a052,
-- Submission/Obl/hs304_lie_of_no_padic/Newman/Metric.lean.
import Mathlib
import Submission.Obl.hs304_newman_cyclic_rigidity.CyclicDegree
import Submission.Obl.hs304_newman_small_prime_orbits.Orientation

/-!
# Newman's theorem, metric form, in a Euclidean chart

`local_metric_newman`: a homeomorphism `g` of prime period `p` of an open set `A ⊆ ℝ^(k+2)`
whose powers move every point of a ball `B(c, R) ⊆ A` by less than `ε` (`10 ε ≤ R`) fixes
`B(c, R/2 - ε)` pointwise.

Proof: the orbit average `f = (1/p) ∑ gᵐ` is `g`-invariant and `ε`-close to the identity, so
on `W = {x ∈ B(c,R) | ‖f x - c‖ < R/2}` its degree at any `y ∈ B(c, R/2 - ε)` is `1`
(straight-line homotopy to the identity). If `g y ≠ y`, the fiber `f⁻¹(y)` has no fixed point,
and `g` preserves the local orientation near it (`Newman.Orientation`), so the seed's cyclic
covering argument makes `p` divide that degree: contradiction.

The cyclic divisibility input is supplied in every dimension `k + 2` by the accepted
`hs304_newman_cyclic_rigidity.CyclicDegree` module.
-/

open Set Function Topology Metric
open Submission.Seed.HSPort.hs_newman

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace Submission.Obl.hs304_newman_small_prime_orbits

/-- The divisibility statement of the seed's `cyclic_dvd_localDegree`, in dimension `k + 2`. -/
def CyclicDvdStatement (k : ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X] [LocallyCompactSpace X]
    [Nonempty X] {W : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {f : C(closure W, EuclideanSpace ℝ (Fin (k + 2)))} {y : EuclideanSpace ℝ (Fin (k + 2))}
    (D : CompactifiedLocalMap W f y) (i : C(X, EuclideanSpace ℝ (Fin (k + 2))))
    (hi : IsOpenEmbedding i) (g : X ≃ₜ X) {p : ℕ} (_hp : Nat.Prime p)
    (_hperiod : (g : X → X)^[p] = id) (_hfree : ∀ x, g x ≠ x)
    (_hg : Cyclic.Relative.pushLocalFamily g
      (fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1) =
        fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1)
    (F : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (_hFg : ∀ x, F (g x) = F x)
    (_hK : IsCompact (F ⁻¹' {y}))
    (_hD : MapsTo D.map (OnePoint.some '' (i '' (F ⁻¹' {y})))ᶜ
      ({((0 : EuclideanSpace ℝ (Fin (k + 2))) : OnePoint _)}ᶜ))
    (_hmap : ∀ x, D.map (OnePoint.some (i x)) = ballCollapse y D.radius (F x)),
    (p : ℤ) ∣ D.degree (Relative.orientedEuclideanCoordinate k)

theorem cyclicDvdStatement (k : ℕ) : CyclicDvdStatement k := by
  intro X _ _ _ _ _ W f y D i hi g p hp hperiod hfree hg F hFg hK hD hmap
  exact Submission.Obl.hs304_newman_cyclic_rigidity.cyclic_dvd_localDegree k
    D i hi g hp hperiod hfree hg F hFg hK hD hmap

variable {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin (k + 2)))}

/-- The orbit average `(1/p) ∑_{m<p} gᵐ x` of a homeomorphism of an open Euclidean set. -/
def orbitAverage (g : A ≃ₜ A) (p : ℕ) (x : A) : EuclideanSpace ℝ (Fin (k + 2)) :=
  (p : ℝ)⁻¹ • ∑ m ∈ Finset.range p, (((g : A → A)^[m] x : A) : EuclideanSpace ℝ (Fin (k + 2)))

lemma continuous_orbitAverage (g : A ≃ₜ A) (p : ℕ) : Continuous (orbitAverage g p) := by
  have hc : ∀ m, Continuous fun x : A =>
      (((g : A → A)^[m] x : A) : EuclideanSpace ℝ (Fin (k + 2))) :=
    fun m => continuous_subtype_val.comp (g.continuous.iterate m)
  unfold orbitAverage
  fun_prop

lemma orbitAverage_apply_self (g : A ≃ₜ A) {p : ℕ} (hperiod : (g : A → A)^[p] = id) (x : A) :
    orbitAverage g p (g x) = orbitAverage g p x := by
  unfold orbitAverage
  congr 1
  have h1 := Finset.sum_range_succ
    (fun m => (((g : A → A)^[m] x : A) : EuclideanSpace ℝ (Fin (k + 2)))) p
  have h2 := Finset.sum_range_succ'
    (fun m => (((g : A → A)^[m] x : A) : EuclideanSpace ℝ (Fin (k + 2)))) p
  have h3 : ∀ m, (g : A → A)^[m] (g x) = (g : A → A)^[m + 1] x :=
    fun m => (Function.iterate_succ_apply _ _ _).symm
  simp only [h3]
  simp only [hperiod, id_eq, Function.iterate_zero_apply] at h1 h2
  exact add_right_cancel (h2.symm.trans h1)

lemma orbitAverage_of_fixed (g : A ≃ₜ A) {p : ℕ} (hp : 0 < p) (x : A) (hx : g x = x) :
    orbitAverage g p x = x := by
  have hiter : ∀ m, (g : A → A)^[m] x = x := fun m => Function.iterate_fixed hx m
  unfold orbitAverage
  simp only [hiter, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hp.ne'),
    one_smul]

lemma dist_orbitAverage_lt (g : A ≃ₜ A) {p : ℕ} (hp : 0 < p) (x : A) {ε : ℝ}
    (hx : ∀ m, dist (((g : A → A)^[m] x : A) : EuclideanSpace ℝ (Fin (k + 2))) x < ε) :
    dist (orbitAverage g p x) x < ε := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsum : orbitAverage g p x - (x : EuclideanSpace ℝ (Fin (k + 2))) = (p : ℝ)⁻¹ •
      ∑ m ∈ Finset.range p, ((((g : A → A)^[m] x : A) : EuclideanSpace ℝ (Fin (k + 2))) - x) := by
    unfold orbitAverage
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hpR.ne', one_smul]
  rw [dist_eq_norm, hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpR.le)]
  calc (p : ℝ)⁻¹ * ‖∑ m ∈ Finset.range p,
        ((((g : A → A)^[m] x : A) : EuclideanSpace ℝ (Fin (k + 2))) - x)‖
      ≤ (p : ℝ)⁻¹ * ∑ m ∈ Finset.range p,
        ‖(((g : A → A)^[m] x : A) : EuclideanSpace ℝ (Fin (k + 2))) - x‖ := by
        gcongr
        exact norm_sum_le _ _
    _ < (p : ℝ)⁻¹ * ∑ m ∈ Finset.range p, ε := by
        apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hpR)
        apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hp⟩
        intro m _
        rw [← dist_eq_norm]
        exact hx m
    _ = ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- **Newman's theorem, metric form, in a Euclidean chart.** A homeomorphism of prime period of
an open set `A ⊆ ℝ^(k+2)` whose powers move every point of the ball `B(c, R) ⊆ A` by less
than `ε`, with `10 ε ≤ R`, fixes the ball `B(c, R/2 - ε)` pointwise. -/
theorem local_metric_newman (hdvd : CyclicDvdStatement k)
    (hA : IsOpen A) (g : A ≃ₜ A) {p : ℕ}
    (hp : p.Prime) (hperiod : (g : A → A)^[p] = id) (c : EuclideanSpace ℝ (Fin (k + 2)))
    {R ε : ℝ} (hε : 0 < ε) (hR : 10 * ε ≤ R) (hball : closedBall c R ⊆ A)
    (hdisp : ∀ x : A, dist (x : EuclideanSpace ℝ (Fin (k + 2))) c < R →
      ∀ m : ℕ, dist (((g : A → A)^[m] x : A) : EuclideanSpace ℝ (Fin (k + 2))) x < ε) :
    ∀ x : A, dist (x : EuclideanSpace ℝ (Fin (k + 2))) c < R / 2 - ε → g x = x := by
  classical
  intro y0 hy0
  by_contra hmoved
  have : LocallyCompactSpace A := hA.locallyCompactSpace
  let f : A → EuclideanSpace ℝ (Fin (k + 2)) := orbitAverage g p
  have hf : Continuous f := continuous_orbitAverage g p
  have hfg : ∀ x, f (g x) = f x := orbitAverage_apply_self g hperiod
  have hfclose : ∀ x : A, dist (x : EuclideanSpace ℝ (Fin (k + 2))) c < R →
      dist (f x) x < ε := fun x hx => dist_orbitAverage_lt g hp.pos x (hdisp x hx)
  let W : Set A := {x | dist (x : EuclideanSpace ℝ (Fin (k + 2))) c < R ∧ dist (f x) c < R / 2}
  have hW : IsOpen W :=
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).inter
      (isOpen_lt (hf.dist continuous_const) continuous_const)
  have hWbound : ∀ x ∈ W, dist (x : EuclideanSpace ℝ (Fin (k + 2))) c < R / 2 + ε := by
    intro x hx
    have h1 := hfclose x hx.1
    calc dist (x : EuclideanSpace ℝ (Fin (k + 2))) c
        ≤ dist (x : EuclideanSpace ℝ (Fin (k + 2))) (f x) + dist (f x) c := dist_triangle _ _ _
      _ < ε + R / 2 := by rw [dist_comm]; exact add_lt_add h1 hx.2
      _ = R / 2 + ε := by ring
  have hgWmaps : MapsTo g W W := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have h1 := hdisp x hx.1 1
      simp only [Function.iterate_one] at h1
      have h2 := hWbound x hx
      calc dist ((g x : A) : EuclideanSpace ℝ (Fin (k + 2))) c
          ≤ dist ((g x : A) : EuclideanSpace ℝ (Fin (k + 2))) x +
            dist (x : EuclideanSpace ℝ (Fin (k + 2))) c := dist_triangle _ _ _
        _ < ε + (R / 2 + ε) := add_lt_add h1 h2
        _ ≤ R := by linarith
    · show dist (f (g x)) c < R / 2
      rw [hfg]
      exact hx.2
  have hgW : g '' W = W := by
    apply Subset.antisymm (image_subset_iff.mpr hgWmaps)
    intro x hx
    refine ⟨(g : A → A)^[p - 1] x, hgWmaps.iterate (p - 1) hx, ?_⟩
    have h := congrFun hperiod x
    rw [← Nat.sub_add_cancel hp.one_le, Function.iterate_succ_apply'] at h
    exact h
  let C : Set A := {x | dist (x : EuclideanSpace ℝ (Fin (k + 2))) c ≤ R / 2 + ε}
  have hCclosed : IsClosed C :=
    isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const
  have hCcompact : IsCompact C := by
    have hCeq : C = (Subtype.val : A → EuclideanSpace ℝ (Fin (k + 2))) ⁻¹'
        closedBall c (R / 2 + ε) := rfl
    rw [hCeq]
    refine Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _) ?_
    rw [Subtype.range_coe]
    exact (closedBall_subset_closedBall (by linarith)).trans hball
  have hWc : IsCompact (closure W) :=
    hCcompact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => (hWbound x hx).le) hCclosed)
  have hfront : ∀ x ∈ frontier W, dist (f x) c = R / 2 ∧
      dist (x : EuclideanSpace ℝ (Fin (k + 2))) c < R := by
    intro x hx
    rw [hW.frontier_eq] at hx
    have hS : closure W ⊆ {x : A | dist (x : EuclideanSpace ℝ (Fin (k + 2))) c ≤ R / 2 + ε ∧
        dist (f x) c ≤ R / 2} :=
      closure_minimal (fun z hz => ⟨(hWbound z hz).le, hz.2.le⟩)
        (hCclosed.inter (isClosed_le (hf.dist continuous_const) continuous_const))
    obtain ⟨h1, h2⟩ := hS hx.1
    have h1' : dist (x : EuclideanSpace ℝ (Fin (k + 2))) c < R := by linarith
    have h3 : ¬ dist (f x) c < R / 2 := fun h => hx.2 ⟨h1', h⟩
    exact ⟨le_antisymm h2 (not_lt.mp h3), h1'⟩
  let y : EuclideanSpace ℝ (Fin (k + 2)) := y0
  have hy0R : dist (y0 : EuclideanSpace ℝ (Fin (k + 2))) c < R := by linarith
  have hyW : y0 ∈ W := by
    refine ⟨hy0R, ?_⟩
    have h1 := hfclose y0 hy0R
    calc dist (f y0) c ≤ dist (f y0) y0 + dist (y0 : EuclideanSpace ℝ (Fin (k + 2))) c :=
          dist_triangle _ _ _
      _ < ε + (R / 2 - ε) := add_lt_add h1 hy0
      _ = R / 2 := by ring
  have hy : y ∉ f '' frontier W := by
    rintro ⟨x, hx, hfx⟩
    have h := (hfront x hx).1
    rw [hfx] at h
    linarith
  let e := Relative.orientedEuclideanCoordinate k
  obtain ⟨D⟩ := nonempty_compactifiedLocalMap_ambient hA W hW hWc ⟨f, hf⟩ y hy
  have hdeg : D.degree e = 1 := by
    rw [← brouwerDegree_eq hA e f hf W hW hWc y hy D]
    let H : unitInterval × A → EuclideanSpace ℝ (Fin (k + 2)) :=
      fun q => (1 - (q.1 : ℝ)) • f q.2 + (q.1 : ℝ) • (q.2 : EuclideanSpace ℝ (Fin (k + 2)))
    have hH : Continuous H := by
      have := hf
      fun_prop
    have havoid : ∀ t : unitInterval,
        (fun _ => y) t ∉ (fun x : A => H (t, x)) '' frontier W := by
      intro t
      rintro ⟨x, hx, hHx⟩
      obtain ⟨hfx, hxR⟩ := hfront x hx
      have hxf := hfclose x hxR
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      have hdecomp : f x - c = (H (t, x) - c) + (t : ℝ) • (f x - (x : EuclideanSpace ℝ (Fin (k + 2)))) := by
        simp only [H]
        module
      have hle : R / 2 ≤ dist (H (t, x)) c + ε := by
        rw [← hfx, dist_eq_norm, hdecomp, dist_eq_norm]
        calc ‖(H (t, x) - c) + (t : ℝ) • (f x - (x : EuclideanSpace ℝ (Fin (k + 2))))‖
            ≤ ‖H (t, x) - c‖ + ‖(t : ℝ) • (f x - (x : EuclideanSpace ℝ (Fin (k + 2))))‖ :=
              norm_add_le _ _
          _ = ‖H (t, x) - c‖ + (t : ℝ) * dist (f x) x := by
              rw [norm_smul, Real.norm_of_nonneg ht0, dist_eq_norm]
          _ ≤ ‖H (t, x) - c‖ + ε := by
              have := dist_nonneg (x := f x) (y := (x : EuclideanSpace ℝ (Fin (k + 2))))
              nlinarith
      change H (t, x) = y at hHx
      rw [hHx] at hle
      linarith
    have h := brouwerDegree_homotopy hA e W hW hWc H hH (fun _ => y) continuous_const havoid
    have h0 : (fun x : A => H (0, x)) = f := by
      funext x
      simp [H]
    have h1 : (fun x : A => H (1, x)) = fun x : A => (x : EuclideanSpace ℝ (Fin (k + 2))) := by
      funext x
      simp [H]
    rw [h0, h1] at h
    rw [h]
    exact brouwerDegree_identity hA k e W hW hWc y0 hyW
  have hex : ∃ x ∈ W, f x = y := by
    by_contra h
    push Not at h
    have hzero := D.degree_eq_zero (fun x hx =>
      h (ambientClosureLift W hWc x) ((ambientClosureLift_mem_iff W hWc x).mpr hx)) (k + 1) e
    rw [hdeg] at hzero
    exact one_ne_zero hzero
  have hfree : ∀ x ∈ W, f x = y → g x ≠ x := by
    intro x _ hfx hgx
    have hfx' : f x = (x : EuclideanSpace ℝ (Fin (k + 2))) := orbitAverage_of_fixed g hp.pos x hgx
    have hxy : x = y0 := Subtype.ext (hfx'.symm.trans hfx)
    exact hmoved (hxy ▸ hgx)
  obtain ⟨N, hN, hKN, hcNW, hcN, hgN, horbit⟩ :=
    Cyclic.free_neighborhood_of_fiber g hp hperiod hf hfg hW hWc hgW y hy hfree
  have hNW : N ⊆ W := subset_closure.trans hcNW
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have hmemN : ∀ x : A, x ∈ N ↔ g x ∈ N := fun x =>
    (Set.ext_iff.mp (Cyclic.preimage_eq_of_image_eq g hgN) x).symm
  let gN := g.subtype hmemN
  let iA : C(A, EuclideanSpace ℝ (Fin (k + 2))) := ⟨Subtype.val, continuous_subtype_val⟩
  have hiA : IsOpenEmbedding iA := hA.isOpenEmbedding_subtypeVal
  let j : C(N, A) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := hN.isOpenEmbedding_subtypeVal
  let iN := iA.comp j
  have hiN : IsOpenEmbedding iN := hiA.comp hj
  let F : C(N, EuclideanSpace ℝ (Fin (k + 2))) := ⟨fun x => f x.val, hf.comp continuous_subtype_val⟩
  obtain ⟨w, hwW, hfw⟩ := hex
  have : Nonempty N := ⟨⟨w, hKN ⟨hwW, hfw⟩⟩⟩
  have hNperiod : (gN : N → N)^[p] = id := by
    funext x
    apply Subtype.ext
    have hsc : Semiconj (Subtype.val : N → A) gN g := fun _ => rfl
    simpa only [hperiod, id_eq] using hsc.iterate_right p x
  have hNfree : ∀ x, gN x ≠ x := by
    intro x hx
    have hv : g x.val = x.val := congrArg Subtype.val hx
    have heq : (⟨1, hp.one_lt⟩ : Fin p) = ⟨0, hp.pos⟩ :=
      horbit x.val (subset_closure x.property) (by simpa using hv)
    exact Nat.one_ne_zero (congrArg Fin.val heq)
  have hNpres : Cyclic.Relative.pushLocalFamily gN
      (fun x => (Relative.embeddedEuclideanCoordinate k iN hiN x).symm 1) =
        fun x => (Relative.embeddedEuclideanCoordinate k iN hiN x).symm 1 := by
    apply (Cyclic.Relative.pushLocalFamily_eq_iff _ _).mpr
    intro x
    apply generator_preserved_of_embedding j hj iA hiA gN g (fun _ => rfl) x
    have hxW : (x.val : A) ∈ W := hNW x.property
    have hxc := hWbound x.val hxW
    apply homeomorphPointEquiv_generator_of_close iA hiA g (j x) (3 * ε) (by linarith)
    · intro z hz
      show z ∈ range (Subtype.val : A → EuclideanSpace ℝ (Fin (k + 2)))
      rw [Subtype.range_coe]
      apply hball
      have hz' : dist z (x.val : EuclideanSpace ℝ (Fin (k + 2))) ≤ 3 * ε := hz
      rw [mem_closedBall]
      calc dist z c ≤ dist z (x.val : EuclideanSpace ℝ (Fin (k + 2))) +
            dist (x.val : EuclideanSpace ℝ (Fin (k + 2))) c := dist_triangle _ _ _
        _ ≤ 3 * ε + (R / 2 + ε) := add_le_add hz' hxc.le
        _ ≤ R := by linarith
    · intro z hz
      have hz' : dist (z : EuclideanSpace ℝ (Fin (k + 2)))
          (x.val : EuclideanSpace ℝ (Fin (k + 2))) ≤ 3 * ε := hz
      have hzc : dist (z : EuclideanSpace ℝ (Fin (k + 2))) c < R := by
        calc dist (z : EuclideanSpace ℝ (Fin (k + 2))) c
            ≤ dist (z : EuclideanSpace ℝ (Fin (k + 2))) (x.val : EuclideanSpace ℝ (Fin (k + 2))) +
              dist (x.val : EuclideanSpace ℝ (Fin (k + 2))) c := dist_triangle _ _ _
          _ < 3 * ε + (R / 2 + ε) := add_lt_add_of_le_of_lt hz' hxc
          _ ≤ R := by linarith
      have h1 := hdisp z hzc 1
      simp only [Function.iterate_one] at h1
      change dist ((g z : A) : EuclideanSpace ℝ (Fin (k + 2))) z < 3 * ε / 2
      linarith
  have hFcompact : IsCompact (F ⁻¹' {y}) := by
    have hK := Cyclic.isCompact_fiber hWc hf y hy
    have hpre : F ⁻¹' {y} = (Subtype.val : N → A) ⁻¹' (W ∩ f ⁻¹' {y}) := by
      ext x
      exact ⟨fun hx => ⟨hNW x.property, hx⟩, fun hx => hx.2⟩
    rw [hpre]
    exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (by simpa only [Subtype.range_coe] using hKN)
  have hD : MapsTo D.map (OnePoint.some '' (iN '' (F ⁻¹' {y})))ᶜ
      ({((0 : EuclideanSpace ℝ (Fin (k + 2))) : OnePoint _)}ᶜ) := by
    intro b hb hzero
    have hbzero : b ∈ D.map ⁻¹' {((0 : EuclideanSpace ℝ (Fin (k + 2))) : OnePoint _)} := hzero
    rw [D.zero_fiber] at hbzero
    obtain ⟨v, ⟨hv, hvW, hfv⟩, rfl⟩ := hbzero
    let x := ambientClosureLift W hWc ⟨v, hv⟩
    have hxW : x ∈ W := (ambientClosureLift_mem_iff W hWc ⟨v, hv⟩).mpr hvW
    have hfx : f x = y := hfv
    exact hb ⟨v, ⟨⟨x, hKN ⟨hxW, hfx⟩⟩, hfx, rfl⟩, rfl⟩
  have hmap : ∀ x, D.map (OnePoint.some (iN x)) = ballCollapse y D.radius (F x) := by
    intro x
    have hxW : iN x ∈ ambientSet W := ⟨x.val, hNW x.property, rfl⟩
    exact D.map_coe ⟨iN x, subset_closure hxW⟩
  have hdvd' := hdvd D iN hiN gN hp hNperiod hNfree hNpres F (fun x => hfg x.val) hFcompact hD hmap
  rw [hdeg] at hdvd'
  have hdvdNat : p ∣ 1 := by exact_mod_cast hdvd'
  exact hp.not_dvd_one hdvdNat

end Submission.Obl.hs304_newman_small_prime_orbits
