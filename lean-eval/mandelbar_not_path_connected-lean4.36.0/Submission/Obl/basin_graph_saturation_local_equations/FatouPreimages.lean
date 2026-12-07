import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.FatouSymmetry

/-!
# Thin preimages of bounded Fatou components

Every bounded Fatou component `W` (a component of the interior of the filled Julia set) of
`F = T̄_c^10` has a preimage component all of whose points are `ρ`-close to the Julia set, for
any `ρ > 0`. Only finitely many components contain a disc of radius `ρ` (their centres are
`ρ`-separated in a bounded set), so it suffices that `W` has infinitely many preimage
components. If it had finitely many, all of them would be periodic; then `-Y` and `Y` would be
the same periodic preimage component of each of them (`F (-w) = F w`), so each would contain `0`
by the symmetry lemma; following the critical point back through `f(±w₁) = 0` would put `0` in
the immediate basin `U`, which `f` would then map into itself, contradicting the period `5`.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- A continuous self-map of `S` maps components of `S` into components. -/
lemma mapsTo_connectedComponentIn_of_mapsTo {g : ℂ → ℂ} {S : Set ℂ} (hg : Continuous g)
    (hS : MapsTo g S S) {a : ℂ} (ha : a ∈ S) :
    MapsTo g (connectedComponentIn S a) (connectedComponentIn S (g a)) := by
  have hpre : IsPreconnected (g '' connectedComponentIn S a) :=
    isPreconnected_connectedComponentIn.image g hg.continuousOn
  have hsub : g '' connectedComponentIn S a ⊆ S := by
    rintro _ ⟨u, hu, rfl⟩; exact hS (connectedComponentIn_subset _ _ hu)
  intro u hu
  exact hpre.subset_connectedComponentIn ⟨a, mem_connectedComponentIn ha, rfl⟩ hsub ⟨u, hu, rfl⟩

lemma tantibar_surjective (c : ℂ) : Surjective (Tantibar c) := by
  intro y
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y - c) (by norm_num : 0 < 2)
  refine ⟨conj s, ?_⟩
  simp only [Tantibar, Complex.conj_conj, hs, sub_add_cancel]

lemma tantibar_iterate_surjective (c : ℂ) (n : ℕ) : Surjective ((Tantibar c)^[n]) :=
  (tantibar_surjective c).iterate n

/-- A bounded set whose points are pairwise `ρ`-separated is finite. -/
lemma finite_of_separated {S : Set ℂ} (hS : Bornology.IsBounded S) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) : S.Finite := by
  classical
  obtain ⟨t, -, htfin, hcover⟩ :=
    (hS.isCompact_closure).finite_cover_balls (e := ρ / 2) (by positivity)
  have hmaps : ∀ x ∈ S, ∃ y ∈ t, x ∈ ball y (ρ / 2) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (subset_closure hx))
    exact ⟨y, hy, hxy⟩
  choose! g hg hgx using hmaps
  apply Set.Finite.of_finite_image (f := g) (htfin.subset (by rintro _ ⟨x, hx, rfl⟩; exact hg x hx))
  intro x hx y hy hxy
  by_contra hne
  have h1 := mem_ball.mp (hgx x hx)
  have h2 := mem_ball.mp (hgx y hy)
  rw [hxy] at h1
  have := dist_triangle x (g y) y
  rw [dist_comm (g y) y] at this
  have := hsep x hx y hy hne
  linarith

variable {c z : ℂ}

section Preimages

variable (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
  (hfix : (Tantibar c)^[5] z = z)
  (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
  (hd : deriv ((Tantibar c)^[10]) z = 1)
  (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
  (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
include hinj hfix hper hd hd2 ht

/-- **Thin preimage components.** Every component `W` of the interior of the filled Julia set
has a preimage component under some `F^k` all of whose points lie within `ρ` of the Julia set. -/
theorem exists_thin_preimage {U : Set ℂ} (hUK : U = connectedComponentIn (interior (filledJulia c)) c)
    (hUb : ∀ w ∈ U, Tendsto (fun n : ℕ => ((Tantibar c)^[10])^[n] w) atTop (𝓝 z))
    {w₀ : ℂ} (hw₀ : w₀ ∈ interior (filledJulia c)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v ∈ interior (filledJulia c), ∃ k : ℕ,
      ((Tantibar c)^[10])^[k] v ∈ connectedComponentIn (interior (filledJulia c)) w₀ ∧
      ∀ u ∈ connectedComponentIn (interior (filledJulia c)) v,
        Metric.infDist u (frontier (filledJulia c)) < ρ := by
  classical
  set IK := interior (filledJulia c) with hIK
  set W := connectedComponentIn IK w₀ with hW
  set F := (Tantibar c)^[10] with hFdef
  have hFc : Continuous F := continuous_tantibar_iterate c 10
  have hFIK : MapsTo F IK IK :=
    Submission.Obl.parabolic_basin_jordan_boundary.mapsTo_interior_filledJulia c 10
  have hFkIK : ∀ k, MapsTo (F^[k]) IK IK := fun k => hFIK.iterate k
  have hFkc : ∀ k, Continuous (F^[k]) := fun k => hFc.iterate k
  have hcomp_map : ∀ k, ∀ a ∈ IK, MapsTo (F^[k]) (connectedComponentIn IK a)
      (connectedComponentIn IK (F^[k] a)) :=
    fun k a ha => mapsTo_connectedComponentIn_of_mapsTo (hFkc k) (hFkIK k) ha
  have hmemIK : ∀ k v, F^[k] v ∈ IK → v ∈ IK := fun k v h => by
    rw [hFdef, ← iterate_mul] at h
    exact (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff
      c v (10 * k)).mp h
  have hsame : ∀ a b u, u ∈ connectedComponentIn IK a → u ∈ connectedComponentIn IK b →
      connectedComponentIn IK a = connectedComponentIn IK b := fun a b u ha hb =>
    (connectedComponentIn_eq ha).trans (connectedComponentIn_eq hb).symm
  have hF_neg : ∀ w, F (-w) = F w := fun w => ten_neg c w
  -- the critical point lies in the interior, but not in the immediate basin
  have hcK : c ∈ IK :=
    Submission.Obl.parabolic_basin_jordan_boundary.criticalTail_subset_interior_filledJulia
      hinj hfix hd hd2 ht ⟨0, rfl⟩
  have h0K : (0 : ℂ) ∈ IK := by
    apply (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff
      c 0 1).mp
    simpa [Tantibar] using hcK
  have h0U : (0 : ℂ) ∉ U := by
    intro h0
    have hfU : MapsTo (Tantibar c) U U := by
      have hm := mapsTo_connectedComponentIn_of_mapsTo (continuous_tantibar_iterate c 1)
        (Submission.Obl.parabolic_basin_jordan_boundary.mapsTo_interior_filledJulia c 1)
        (show (0 : ℂ) ∈ IK from h0K)
      simp only [Function.iterate_one] at hm
      intro w hw
      have hw' : w ∈ connectedComponentIn IK 0 := by
        rw [hUK] at h0 hw
        rw [hsame 0 c 0 (mem_connectedComponentIn h0K) h0]; exact hw
      have := hm hw'
      have hf0 : Tantibar c 0 = c := by simp [Tantibar]
      rw [hf0, ← hUK] at this
      exact this
    have hz1 : Tantibar c z = z := by
      have hcU : c ∈ U := hUK ▸ mem_connectedComponentIn hcK
      have h1 := hUb _ (hfU hcU)
      have h2 : Tendsto (fun n => Tantibar c ((F^[n]) c)) atTop (𝓝 (Tantibar c z)) :=
        ((continuous_tantibar_iterate c 1).tendsto z).comp (hUb c hcU)
      have heq : (fun n => (F^[n]) (Tantibar c c)) = fun n => Tantibar c ((F^[n]) c) := by
        funext n
        rw [hFdef, ← iterate_mul, ← iterate_succ_apply' (Tantibar c), ← iterate_succ_apply]
      rw [heq] at h1
      exact tendsto_nhds_unique h2 h1
    exact hper 1 (by norm_num) (by norm_num) (by simpa using hz1)
  -- the set of preimage components of `W`
  set B : Set (Set ℂ) := {Z | ∃ v ∈ IK, ∃ k : ℕ, F^[k] v ∈ W ∧ Z = connectedComponentIn IK v}
    with hB
  by_contra hall
  push Not at hall
  -- every preimage component is fat, hence `B` is finite
  have hBfin : B.Finite := by
    have hfat : ∀ Z ∈ B, ∃ u ∈ Z, ball u ρ ⊆ Z := by
      rintro Z ⟨v, hv, k, hk, rfl⟩
      obtain ⟨u, hu, hρu⟩ := hall v hv k hk
      refine ⟨u, hu, ?_⟩
      have hball : ball u ρ ⊆ IK := by
        have huIK : u ∈ IK := connectedComponentIn_subset _ _ hu
        have hcov : ball u ρ ⊆ IK ∪ (filledJulia c)ᶜ := by
          intro y hy
          by_contra hyn
          simp only [mem_union, mem_compl_iff, not_or, not_not] at hyn
          have hyJ : y ∈ frontier (filledJulia c) := ⟨subset_closure hyn.2, hyn.1⟩
          have := Metric.infDist_le_dist_of_mem hyJ (x := u)
          rw [mem_ball, dist_comm] at hy
          linarith
        intro y hy
        by_contra hyIK
        have hyK : y ∈ (filledJulia c)ᶜ := (hcov hy).resolve_left hyIK
        obtain ⟨p, hp, hp1, hp2⟩ := (convex_ball u ρ).isPreconnected IK (filledJulia c)ᶜ
          isOpen_interior
          (Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c).isOpen_compl hcov
          ⟨u, mem_ball_self hρ, huIK⟩ ⟨y, hy, hyK⟩
        exact hp2 (interior_subset hp1)
      exact (convex_ball u ρ).isPreconnected.subset_connectedComponentIn (mem_ball_self hρ) hball
        |>.trans (by rw [← connectedComponentIn_eq hu])
    choose! ctr hctr hctrb using hfat
    have hinjC : InjOn ctr B := by
      intro Z hZ Z' hZ' heq
      rcases hZ with ⟨v, hv, k, hk, rfl⟩
      rcases hZ' with ⟨v', hv', k', hk', rfl⟩
      exact hsame v v' (ctr (connectedComponentIn IK v)) (hctr _ ⟨v, hv, k, hk, rfl⟩)
        (heq ▸ hctr _ ⟨v', hv', k', hk', rfl⟩)
    apply Set.Finite.of_finite_image _ hinjC
    apply finite_of_separated (S := ctr '' B) _ hρ
    · rintro _ ⟨Z, hZ, rfl⟩ _ ⟨Z', hZ', rfl⟩ hne
      by_contra hlt
      push Not at hlt
      have h1 : ctr Z' ∈ Z := hctrb Z hZ (by rw [mem_ball, dist_comm]; exact hlt)
      have h2 : ctr Z' ∈ Z' := hctr Z' hZ'
      apply hne
      rcases hZ with ⟨v, hv, k, hk, rfl⟩
      rcases hZ' with ⟨v', hv', k', hk', rfl⟩
      rw [hsame v v' _ h1 h2]
    · apply (Submission.Obl.parabolic_basin_jordan_boundary.isCompact_filledJulia c).isBounded.subset
      rintro _ ⟨Z, hZ, rfl⟩
      rcases hZ with ⟨v, hv, k, hk, rfl⟩
      exact interior_subset (connectedComponentIn_subset _ _ (hctr _ ⟨v, hv, k, hk, rfl⟩))
  -- with `B` finite, every preimage component is periodic
  have hper' : ∀ v ∈ IK, ∀ k : ℕ, F^[k] v ∈ W → ∃ q : ℕ, 0 < q ∧
      F^[q] v ∈ connectedComponentIn IK v := by
    intro v hv k hk
    have hpre : ∀ x, ∃ y, F y = x := fun x => tantibar_iterate_surjective c 10 x
    choose pre hpre' using hpre
    let orb : ℕ → ℂ := fun i => pre^[i] v
    have horb : ∀ i, F^[i] (orb i) = v := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        show F^[i + 1] (pre^[i + 1] v) = v
        rw [iterate_succ_apply, iterate_succ_apply' pre, hpre']
        exact ih
    have horbIK : ∀ i, orb i ∈ IK := fun i => hmemIK i _ (by rw [horb i]; exact hv)
    have horbB : ∀ i, connectedComponentIn IK (orb i) ∈ B := fun i =>
      ⟨orb i, horbIK i, k + i, by rw [iterate_add_apply, horb i]; exact hk, rfl⟩
    have : Finite B := hBfin.to_subtype
    obtain ⟨i, j, hij, hval⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => (⟨connectedComponentIn IK (orb i), horbB i⟩ : B))
    have hval' : connectedComponentIn IK (orb i) = connectedComponentIn IK (orb j) :=
      congrArg Subtype.val hval
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hval.symm hval'.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine ⟨j - i, by omega, ?_⟩
    have hFpre : ∀ m x, F^[m] (pre^[m] x) = x := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [iterate_succ_apply, iterate_succ_apply' pre, hpre']
        exact ih x
    have hji : F^[j - i] (orb j) = orb i := by
      show F^[j - i] (pre^[j] v) = pre^[i] v
      rw [show j = (j - i) + i by omega, iterate_add_apply, show (j - i) + i - i = j - i by omega]
      exact hFpre (j - i) _
    have hmapsj := hcomp_map (j - i) (orb j) (horbIK j)
    rw [hji, ← hval'] at hmapsj
    -- `orb i` lies in its own component, which `F^(j-i)` maps into itself
    have h1 : F^[j - i] (orb i) ∈ connectedComponentIn IK (orb i) :=
      hmapsj (mem_connectedComponentIn (horbIK i))
    have h2 := hcomp_map i (orb i) (horbIK i) h1
    rw [horb i, ← iterate_add_apply, add_comm, iterate_add_apply, horb i] at h2
    exact h2
  -- preimages of preimage components lie in the component of `0`
  have hin0 : ∀ v ∈ IK, ∀ k : ℕ, F^[k] v ∈ W → ∀ y, F y ∈ connectedComponentIn IK v →
      y ∈ connectedComponentIn IK 0 := by
    intro v hv k hk y hy
    have hyIK : y ∈ IK := hmemIK 1 y (by
      simpa using connectedComponentIn_subset _ _ hy)
    have hFkW : F^[k + 1] y ∈ W := by
      have h1 := hcomp_map k v hv hy
      rw [iterate_succ_apply]
      rwa [← connectedComponentIn_eq (hk : F^[k] v ∈ W)] at h1
    have hnyIK : -y ∈ IK := neg_mem_interior_filledJulia_iff.mpr hyIK
    have hFkWn : F^[k + 1] (-y) ∈ W := by
      rw [iterate_succ_apply, hF_neg, ← iterate_succ_apply]; exact hFkW
    obtain ⟨q₁, hq₁, hq₁m⟩ := hper' y hyIK (k + 1) hFkW
    obtain ⟨q₂, hq₂, hq₂m⟩ := hper' (-y) hnyIK (k + 1) hFkWn
    -- a common period
    have hiter : ∀ (a : ℂ), a ∈ IK → ∀ q, 0 < q → F^[q] a ∈ connectedComponentIn IK a →
        ∀ m, F^[q * m] a ∈ connectedComponentIn IK a := by
      intro a ha q _ hqa m
      induction m with
      | zero => simpa using mem_connectedComponentIn ha
      | succ m ih =>
        rw [Nat.mul_succ, add_comm, iterate_add_apply]
        have hself : MapsTo (F^[q]) (connectedComponentIn IK a) (connectedComponentIn IK a) := by
          intro u hu
          have := hcomp_map q a ha hu
          rwa [← connectedComponentIn_eq hqa] at this
        exact hself ih
    have hA := hiter y hyIK q₁ hq₁ hq₁m q₂
    have hB' := hiter (-y) hnyIK q₂ hq₂ hq₂m q₁
    have hQ : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
    have heqF : F^[q₁ * q₂] (-y) = F^[q₁ * q₂] y := by
      obtain ⟨m, hm⟩ : ∃ m, q₁ * q₂ = m + 1 := ⟨q₁ * q₂ - 1, by omega⟩
      rw [hm, iterate_succ_apply, iterate_succ_apply, hF_neg]
    rw [mul_comm q₂ q₁, heqF] at hB'
    have hcomp_eq := hsame y (-y) _ hA hB'
    have hny : -y ∈ connectedComponentIn IK y := hcomp_eq ▸ mem_connectedComponentIn hnyIK
    have h0y := zero_mem_of_neg_mem_component h0K hyIK hny
    rw [hsame 0 y 0 (mem_connectedComponentIn h0K) h0y]
    exact mem_connectedComponentIn hyIK
  -- the component of `0` maps into `W` and is mapped into itself backwards
  obtain ⟨y₀, hy₀⟩ := tantibar_iterate_surjective c 10 w₀
  have hy₀0 : y₀ ∈ connectedComponentIn IK 0 :=
    hin0 w₀ hw₀ 0 (mem_connectedComponentIn hw₀) y₀
      (by rw [show F y₀ = w₀ from hy₀]; exact mem_connectedComponentIn hw₀)
  have hF0W : F^[1] 0 ∈ W := by
    have h1 := hcomp_map 1 0 h0K (show y₀ ∈ connectedComponentIn IK 0 from hy₀0)
    simp only [Function.iterate_one] at h1 ⊢
    have h2 : F y₀ ∈ W := by
      rw [show F y₀ = w₀ from hy₀]; exact mem_connectedComponentIn hw₀
    rw [hW, ← hsame (F 0) w₀ (F y₀) h1 h2]
    exact mem_connectedComponentIn (by simpa using (hFkIK 1) h0K)
  have hback0 : ∀ y, F y ∈ connectedComponentIn IK 0 → y ∈ connectedComponentIn IK 0 :=
    hin0 0 h0K 1 hF0W
  -- the two preimages of `0` under `f`
  have hc0 : c ≠ 0 := by
    intro h
    have := hinj (show (fun n : ℕ => (Tantibar c)^[n] 0) 0 = (fun n : ℕ => (Tantibar c)^[n] 0) 1 by
      simp [Tantibar, h])
    exact absurd this (by norm_num)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-c) (by norm_num : 0 < 2)
  set w₁ := conj s with hw₁
  have hfw₁ : Tantibar c w₁ = 0 := by simp [Tantibar, hw₁, hs]
  have hfw₁' : Tantibar c (-w₁) = 0 := by rw [tantibar_neg]; exact hfw₁
  obtain ⟨p, hp⟩ := tantibar_iterate_surjective c 9 w₁
  obtain ⟨p', hp'⟩ := tantibar_iterate_surjective c 9 (-w₁)
  have hFp : F p = 0 := by
    rw [hFdef, show (10 : ℕ) = 1 + 9 from rfl, iterate_add_apply, hp]; simpa using hfw₁
  have hFp' : F p' = 0 := by
    rw [hFdef, show (10 : ℕ) = 1 + 9 from rfl, iterate_add_apply, hp']; simpa using hfw₁'
  have hp0 : p ∈ connectedComponentIn IK 0 :=
    hback0 p (by rw [hFp]; exact mem_connectedComponentIn h0K)
  have hp'0 : p' ∈ connectedComponentIn IK 0 :=
    hback0 p' (by rw [hFp']; exact mem_connectedComponentIn h0K)
  -- `f^9` maps the component of `0` into the component of `w₁`, which contains `-w₁`
  have h9IK : MapsTo ((Tantibar c)^[9]) IK IK :=
    Submission.Obl.parabolic_basin_jordan_boundary.mapsTo_interior_filledJulia c 9
  have hpIK : p ∈ IK := connectedComponentIn_subset _ _ hp0
  have hm9 := mapsTo_connectedComponentIn_of_mapsTo (continuous_tantibar_iterate c 9) h9IK hpIK
  have hp'p : p' ∈ connectedComponentIn IK p := by
    rw [← connectedComponentIn_eq hp0]; exact hp'0
  have hnw₁ : -w₁ ∈ connectedComponentIn IK w₁ := by
    have := hm9 hp'p
    rwa [hp, hp'] at this
  have hw₁IK : w₁ ∈ IK := by rw [← hp]; exact h9IK hpIK
  have h0w₁ := zero_mem_of_neg_mem_component h0K hw₁IK hnw₁
  -- then `f` maps the component of `0` (which contains `w₁`) into `U`, hitting `0`
  have hw₁0 : w₁ ∈ connectedComponentIn IK 0 := by
    rw [hsame 0 w₁ 0 (mem_connectedComponentIn h0K) h0w₁]; exact mem_connectedComponentIn hw₁IK
  have hm1 := mapsTo_connectedComponentIn_of_mapsTo (continuous_tantibar_iterate c 1)
    (Submission.Obl.parabolic_basin_jordan_boundary.mapsTo_interior_filledJulia c 1) h0K hw₁0
  simp only [Function.iterate_one] at hm1
  rw [hfw₁, show Tantibar c 0 = c by simp [Tantibar], ← hUK] at hm1
  exact h0U hm1

end Preimages

end Submission.Obl.basin_graph_saturation_local_equations
