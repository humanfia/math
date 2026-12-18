-- Adapted from: here:o023
import Submission.Lib.CliffordImplicit.Inverse
import Submission.Lib.CliffordStrip
import Submission.Lib.CliffordMean.Gaussian

/-!
# Recovering an angular height from a perturbed signed section

Keep the first two coordinates and translate the third by the perturbation.
Invert globally and restrict the inverse to the starting graph. The inverses
converge to the identity in every fixed order on compact sets.
-/
open Set Filter Submission.Lib.CliffordAngular.Angular Submission.Lib.CliffordJets
open Submission.Lib.CliffordStrip Submission.Lib.CliffordProfile
open Submission.Lib.CliffordPolynomial (error)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordImplicit

abbrev Triple := ℝ × ℝ × ℝ
abbrev Block := Triple → ℝ
def e (k : ℕ) := Real.sqrt (scale k)
noncomputable def vertical : ℝ →L[ℝ] Triple :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
def deltaQ (B : ℕ → Block) (k : ℕ) := e k • (vertical ∘ B k)
def start (G : Function2) (z : Plane) : Triple := (z.1,z.2,G z)
def proj (p : Triple) := p.2.2
def solve (G : Function2) (B : ℕ → Block) (k : ℕ) : Function2 :=
  proj ∘ (back (deltaQ B) k ∘ start G)

variable {G : ℝ × ℝ → ℝ} {B : ℕ → Block} {k : ℕ}

theorem shift_eq (B : ℕ → Block) (k : ℕ) (r t q : ℝ) :
    shift (deltaQ B) k (r,t,q) = (r,t,q + e k * B k (r,t,q)) := by
  change (r + e k * 0,t + e k * 0,q + e k * B k (r,t,q)) = _
  simp

theorem small (hs : ∀ k, ContDiff ℝ ∞ (B k))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ k p, ‖iteratedFDeriv ℝ j (B k) p‖ ≤ C) :
    Vanishes (deltaQ B) := by
  have h (k : ℕ) : ContDiff ℝ ∞ (vertical ∘ B k) := vertical.contDiff.comp (hs k)
  refine ⟨fun k => (h k).const_smul (e k),fun j ε hε => ?_⟩
  obtain ⟨C,hC⟩ := hb j
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using! Submission.Lib.CliffordMean.scale_limit.sqrt
  have ht := he.norm.mul_const (‖vertical‖ * C)
  rw [norm_zero,zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  intro p
  rw [deltaQ,iteratedFDeriv_const_smul_apply ((h k).of_le (by simp)).contDiffAt,norm_smul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hk
  exact (vertical.norm_iteratedFDeriv_comp_left (hs k).contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (hC k p) (norm_nonneg _))

theorem pointwise (hp : Pair (shift (deltaQ B) k) (back (deltaQ B) k))
    (G : Function2) (r t q : ℝ) :
    q = solve G B k (r,t) ↔ q = G (r,t) - e k * B k (r,t,q) := by
  have hh (a b c : ℝ) : back (deltaQ B) k (start G (r,t)) = (a,b,c) →
      a = r ∧ b = t ∧ c + e k * B k (a,b,c) = G (r,t) := by
    intro he
    have hi := hp.right (start G (r,t))
    rw [he,shift_eq] at hi
    exact Prod.mk.inj hi |>.imp_right (fun h => Prod.mk.inj h)
  constructor
  · rintro rfl
    dsimp only [solve,Function.comp_apply]
    generalize hy : back (deltaQ B) k (start G (r,t)) = y
    obtain ⟨a,b,c⟩ := y
    obtain ⟨rfl,rfl,hc⟩ := hh a b c hy
    exact eq_sub_of_add_eq hc
  · intro h
    have hy : shift (deltaQ B) k (r,t,q) = start G (r,t) := by
      rw [shift_eq,eq_sub_iff_add_eq.mp h]
      rfl
    dsimp only [solve,Function.comp_apply]
    rw [← hy,hp.left]
    rfl

theorem start_smooth (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (start G) :=
  contDiff_fst.prodMk (contDiff_snd.prodMk hg)

theorem proj_smooth : ContDiff ℝ ∞ proj := contDiff_snd.comp contDiff_snd

theorem signed (hp : Pair (shift (deltaQ B) k) (back (deltaQ B) k))
    (hg : Signed G) (ho : ∀ r t q, B k (r,-t,-q) = -B k (r,t,q)) :
    Signed (solve G B k) := by
  refine ⟨proj_smooth.comp (hp.smooth.comp (start_smooth hg.smooth)),fun r t => ?_⟩
  apply Eq.symm
  apply (pointwise hp G r (-t) _).mpr
  rw [hg.odd,ho]
  linarith [(pointwise hp G r t _).mp rfl]

theorem solve_uniform (hg : ContDiff ℝ ∞ G) (hu : Vanishes (deltaQ B)) {S : Set Plane}
    (hS : IsCompact S) (j : ℕ) :
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (solve G B k)) (iteratedFDeriv ℝ j G)
      atTop S := by
  apply uniform_of_jets hS
  intro x _
  have ht : JetTendsto j (atTop ×ˢ 𝓝 x) (fun _ : ℕ × Plane => start G) (start G) Prod.snd x :=
    JetTendsto.fixed tendsto_snd (start_smooth hg).contDiffAt
      (Eventually.of_forall fun _ => (start_smooth hg).contDiffAt)
  have hh := (hu.inverse_jets tendsto_fst ht.value j).comp ht
  exact hh.postcomp proj_smooth

theorem compact_bound {E F : Type*} [NormedAddCommGroup F] [TopologicalSpace E]
    {A : ℕ → E → F} {G : E → F} {S : Set E} (hs : IsCompact S)
    (ha : ∀ k, Continuous (A k)) (hg : Continuous G)
    (hu : TendstoUniformlyOn A G atTop S) :
    ∃ L : ℝ, ∀ k, ∀ z ∈ S, ‖A k z‖ ≤ L := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one)
  choose D hD using fun k => hs.exists_bound_of_continuousOn (ha k).continuousOn
  obtain ⟨M,hM⟩ := ((finite_Iio N).image D).bddAbove
  refine ⟨max M (C+1),fun k z hz => ?_⟩
  rcases lt_or_ge k N with h|h
  · exact (hD k z hz).trans ((hM (mem_image_of_mem _ h)).trans (le_max_left _ _))
  have hi := hN k h z hz
  rw [dist_eq_norm_sub] at hi
  exact ((norm_le_norm_add_norm_sub (G z) (A k z)).trans
    (add_le_add (hC z hz) hi.le)).trans (le_max_right _ _)

theorem implicit_graph (hg : Signed G) (hs : ∀ k, ContDiff ℝ ∞ (B k))
    (ho : ∀ k r t q, B k (r,-t,-q) = -B k (r,t,q))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ k p, ‖iteratedFDeriv ℝ j (B k) p‖ ≤ C) :
    ∃ A : ℕ → Function2, (∀ k : ℕ, Signed (A k)) ∧
      (∀ S : Set Plane, IsCompact S → ∀ j : ℕ, TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ j (A k)) (iteratedFDeriv ℝ j G) atTop S) ∧
      (∀ᶠ k in atTop, ∀ r t q : ℝ, q = A k (r,t) ↔
        q = G (r,t) - Real.sqrt (scale k) * B k (r,t,q)) := by
  classical
  have hu := small hs hb
  let P k := Pair (shift (deltaQ B) k) (back (deltaQ B) k)
  let A k := if P k then solve G B k else G
  refine ⟨A,fun k => ?_,fun S hS j => ?_,?_⟩
  · by_cases h : P k
    · rw [show A k = _ from ite_eq_left h]
      exact signed h hg (ho k)
    rw [show A k = _ from ite_eq_right h]
    exact hg
  · apply (solve_uniform hg.smooth hu hS j).congr
    filter_upwards [hu.paired] with k hk
    rw [show A k = solve G B k from ite_eq_left hk]
    exact Set.eqOn_refl _ _
  · filter_upwards [hu.paired] with k hk
    rw [show A k = solve G B k from ite_eq_left hk]
    exact pointwise hk G

theorem recover (G : Function2) (hg : Signed G) (B : ℕ → Block)
    (hs : ∀ k, ContDiff ℝ ∞ (B k))
    (ho : ∀ k r t q, B k (r,-t,-q) = -B k (r,t,q))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ k p, ‖iteratedFDeriv ℝ j (B k) p‖ ≤ C) :
    ∃ A : ℕ → Function2, (∀ k : ℕ, ContDiff ℝ ∞ (A k) ∧
        ∀ r t : ℝ, (A k) (r,-t) = -(A k) (r,t)) ∧
      (∀ j : ℕ, j ≤ 1 → TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (A k))
        (iteratedFDeriv ℝ j G) atTop {z : Plane | z.2^2 ≤ z.1 ∧ z.1 ≤ 2}) ∧
      (∀ j : ℕ, j ≤ 3 → ∃ L : ℝ, ∀ k : ℕ, ∀ r t : ℝ, t^2 ≤ r → r ≤ 4 →
        ‖iteratedFDeriv ℝ j (A k) (r,t)‖ ≤ L) ∧
      (∀ i j : ℕ, ∃ L : ℝ, ∀ k : ℕ, ∀ r t : ℝ, t^2 ≤ r → r ≤ 1 - error i →
        ‖iteratedFDeriv ℝ j (A k) (r,t)‖ ≤ L) ∧
      (∀ᶠ k in atTop, ∀ r t : ℝ,
        A k (r,t) = G (r,t) - Real.sqrt (scale k) * B k (r,t,A k (r,t))) := by
  obtain ⟨A,ha,hc,he⟩ := implicit_graph hg hs ho hb
  let S : Set Plane := Icc ((0,-2) : Plane) (4,2)
  have hS : IsCompact S := isCompact_Icc
  have hsub (r t : ℝ) (ht : t^2 ≤ r) (hr : r ≤ 4) : (r,t) ∈ S :=
    ⟨⟨(sq_nonneg _).trans ht,by dsimp; nlinarith⟩,hr,by dsimp; nlinarith⟩
  have hM (j : ℕ) := compact_bound hS
    (fun k => (ha k).smooth.continuous_iteratedFDeriv (by simp))
    (hg.smooth.continuous_iteratedFDeriv (by simp)) (hc _ hS j)
  refine ⟨A, fun k => ⟨(ha k).smooth,(ha k).odd⟩,fun j _ => ?_,fun j _ => ?_,fun i j => ?_,?_⟩
  · exact (hc _ hS j).mono (fun z hz => hsub z.1 z.2 hz.1 (hz.2.trans (by norm_num)))
  · obtain ⟨L,hL⟩ := hM j
    exact ⟨L,fun k r t ht hr => hL k _ (hsub _ _ ht hr)⟩
  · obtain ⟨L,hL⟩ := hM j
    have hpos : 0 < error i := by delta error; positivity
    exact ⟨L,fun k r t ht hr => hL k _ (hsub _ _ ht (by linarith))⟩
  · filter_upwards [he] with k hk
    exact fun r t => (hk r t _).mp rfl
end Submission.Lib.CliffordImplicit
