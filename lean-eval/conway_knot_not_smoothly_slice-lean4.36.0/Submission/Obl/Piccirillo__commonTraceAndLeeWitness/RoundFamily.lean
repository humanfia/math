import Submission.Obl.Piccirillo__commonTraceAndLeeWitness.Corner

namespace Submission.Obl.Piccirillo__commonTraceAndLeeWitness

open LeanEval.KnotTheory Set Filter Function Metric
open scoped Topology ContDiff

noncomputable section

def regularAt (p : ℝ → R3) (t : ℝ) : Prop := ContDiffAt ℝ ∞ p t ∧ deriv p t ≠ 0

theorem regularAt_congr {p q : ℝ → R3} {t : ℝ} (h : p =ᶠ[𝓝 t] q) (hq : regularAt q t) :
    regularAt p t := ⟨hq.1.congr_of_eventuallyEq h, h.deriv_eq.trans_ne hq.2⟩

theorem regularAt_comp {p : ℝ → R3} {g : ℝ → ℝ} {t : ℝ} (hp : regularAt p (g t))
    (hg : ContDiffAt ℝ ∞ g t) (hg' : deriv g t ≠ 0) : regularAt (p ∘ g) t := by
  refine ⟨hp.1.comp t hg, ?_⟩
  have h := ((hp.1.differentiableAt (by decide)).hasDerivAt.scomp t
    (hg.differentiableAt (by decide)).hasDerivAt).deriv
  exact h.trans_ne (smul_ne_zero hg' hp.2)

def identityIsotopy : TopAmbientIsotopy where
  H := fun _ x => x
  Hinv := fun _ x => x
  continuous := continuous_snd
  continuous_inv := continuous_snd
  inv_left := fun _ _ => rfl
  inv_right := fun _ _ => rfl
  start := rfl

def composeIsotopies (A B : TopAmbientIsotopy) : TopAmbientIsotopy where
  H := fun t x => B.H t (A.H t x)
  Hinv := fun t x => A.Hinv t (B.Hinv t x)
  continuous := B.continuous.comp (continuous_fst.prodMk A.continuous)
  continuous_inv := A.continuous_inv.comp (continuous_fst.prodMk B.continuous_inv)
  inv_left t x := by rw [B.inv_left, A.inv_left]
  inv_right t x := by rw [A.inv_right, B.inv_right]
  start := by ext1 x; simp [A.start, B.start]

def inverseIsotopy (A : TopAmbientIsotopy) : TopAmbientIsotopy where
  H := A.Hinv
  Hinv := A.H
  continuous := A.continuous_inv
  continuous_inv := A.continuous
  inv_left := A.inv_right
  inv_right := A.inv_left
  start := by ext1 x; simpa [A.start] using A.inv_left 0 x

/-- Near each parameter in D over the given vertex, the two one-sided velocities agree
under a linear projection, and the curve has the germ of the associated corner. -/
def hasCornerAt (p : ℝ → R3) (D : Set ℝ) (c : R3) : Prop :=
  ∃ (a b : R3) (L : R3 →L[ℝ] ℝ), L a = 1 ∧ L b = 1 ∧
    ∀ t ∈ D, p t = c → p =ᶠ[𝓝 t] (fun u => corner c a b (u - t))

/-- Simultaneous rounding on a compact parameter domain. At each step the isotopy
is supported away from the remaining vertices and from the image of the complement
of the local corner charts. -/
theorem round_finitely_many {D : Set ℝ} (hD : IsCompact D) (S : Finset R3)
    (p : ℝ → R3) (hp : Continuous p) (hcorners : ∀ c ∈ S, hasCornerAt p D c)
    (hreg : ∀ t ∈ D, p t ∉ S → regularAt p t) :
    ∃ H : TopAmbientIsotopy, ∀ t ∈ D, regularAt (H.H 1 ∘ p) t := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    exact ⟨identityIsotopy, fun t ht => hreg t ht (by simp)⟩
  | @insert c S hc ih =>
    obtain ⟨a, b, L, hLa, hLb, hmodel⟩ := hcorners c (Finset.mem_insert_self ..)
    let U : Set ℝ := {t | ∃ z : ℝ, p =ᶠ[𝓝 t] fun u => corner c a b (u - z)}
    have hU : IsOpen U := by
      refine isOpen_iff_mem_nhds.mpr fun t ⟨z, hz⟩ => ?_
      filter_upwards [hz.eventuallyEq_nhds] with y hy using ⟨z, hy⟩
    let A := p '' (D \ U) ∪ (S : Set R3)
    have hA : IsClosed A := ((hD.diff hU).image hp).isClosed.union S.finite_toSet.isClosed
    have hcA : c ∉ A := by
      rintro (⟨t, ⟨ht, htu⟩, hpt⟩ | h)
      · exact htu ⟨t, hmodel t ht hpt⟩
      · exact hc h
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hA.isOpen_compl.mem_nhds hcA)
    have hdist {y : R3} (hy : y ∈ A) : r ≤ dist y c := by
      by_contra! h
      exact hball (mem_ball.mpr h) hy
    obtain ⟨H, f, hfix, hf, hfC, hf'⟩ := round_corner c a b L hLa hLb (half_pos hr)
    let q := H.H 1 ∘ p
    have heq {t : ℝ} (ht : p t ∈ A) : q =ᶠ[𝓝 t] p := by
      have hlt : r / 2 < dist (p t) c := (half_lt_self hr).trans_le (hdist ht)
      have hnear := ((hp.dist continuous_const).continuousAt (x := t)).preimage_mem_nhds
        (Ioi_mem_nhds hlt)
      filter_upwards [hnear] with u hu using hfix 1 _ (le_of_lt (mem_Ioi.mp hu))
    have heqS {t : ℝ} {y : R3} (hy : y ∈ S) (hqt : q t = y) : p t = y := by
      have hfy := hfix 1 y ((half_lt_self hr).le.trans (hdist (Or.inr hy)))
      exact (leftInverse_iff_comp.mpr (funext (H.inv_left 1))).injective
        (hqt.trans hfy.symm)
    obtain ⟨G, hG⟩ := ih q ((H.continuous.uncurry_left 1).comp hp) (by
      intro y hy
      obtain ⟨a', b', L', ha', hb', h⟩ := hcorners y (Finset.mem_insert_of_mem hy)
      refine ⟨a', b', L', ha', hb', ?_⟩
      intro t ht hqt
      have hpt := heqS hy hqt
      exact (heq (Or.inr (hpt ▸ hy))).trans (h t ht hpt)) (by
      intro t ht hqt
      by_cases htU : t ∈ U
      · obtain ⟨z, hz⟩ := htU
        have hq : q =ᶠ[𝓝 t] (fun u => f (u - z)) := by
          filter_upwards [hz] with u hu
          exact (congrArg (H.H 1) hu).trans (hf _)
        apply regularAt_congr hq
        exact regularAt_comp (g := fun u => u - z) ⟨hfC.contDiffAt, hf' _⟩
          (contDiffAt_id.sub contDiffAt_const) (by simp)
      · have hlocal := heq (Or.inl ⟨t, ⟨ht, htU⟩, rfl⟩)
        apply regularAt_congr hlocal (hreg t ht ?_)
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact htU ⟨t, hmodel t ht h⟩
        · exact hqt (hlocal.eq_of_nhds ▸ h))
    exact ⟨composeIsotopies H G, hG⟩

end
end Submission.Obl.Piccirillo__commonTraceAndLeeWitness
