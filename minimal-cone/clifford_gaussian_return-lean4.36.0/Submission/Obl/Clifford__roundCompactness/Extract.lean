import Submission.Obl.Clifford__roundCompactness.Bounds

/-! Smooth extraction on the sphere and preservation of the unit ball and edge. -/

open Set Filter CliffordGaussianReturn
open Submission.Lib.CliffordRound Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordRotations Submission.Lib.CliffordJets
open Submission.Obl.Clifford__polynomialCompactness
open scoped Topology ContDiff
noncomputable section

namespace Submission.Obl.Clifford__roundCompactness

variable {k : ℕ} {u : ℕ → Fn k} {g : Fn k} {M : ℕ → ℝ}

/-- Convergence at points moving on the sphere, including along any
subsequence. -/
def Moving (f : ℕ → Fn k) (g : Fn k) : Prop :=
  ∀ (s : ℕ → ℕ), Tendsto s atTop atTop →
  ∀ p ∈ shell k, ∀ x : ℕ → Pt k, (∀ i, x i ∈ shell k) → Tendsto x atTop (𝓝 p) →
  Tendsto (fun i => f (s i) (x i)) atTop (𝓝 (g p))

def WordLimit (u : ℕ → Fn k) (g : Fn k) : Prop :=
  ∀ I : List (Spin k), Moving (fun i => word I (u i)) (word I g)

theorem Moving.atPoint (h : Moving u g) (p : Pt k) (hp : p ∈ shell k) :
    Tendsto (fun i => u i p) atTop (𝓝 (g p)) :=
  h id tendsto_id p hp (fun _ => p) (fun _ => hp) tendsto_const_nhds

theorem wordJets {x : ℕ → Pt k} {p : Pt k} (hx : Tendsto x atTop (𝓝 p))
    (h : ∀ n, JetTendsto n atTop u g x p) (I : List (Spin k)) (n : ℕ) :
    JetTendsto n atTop (fun i => word I (u i)) (word I g) x p := by
  induction I generalizing n with
  | nil => exact h n
  | cons j I ih =>
    have ht : ContDiff ℝ ∞ (Angular.turn j) := by unfold Angular.turn; fun_prop
    have hv : JetTendsto n atTop (fun _ => Angular.turn j) (Angular.turn j) x p :=
      JetTendsto.fixed hx ht.contDiffAt (Eventually.of_forall fun _ => ht.contDiffAt)
    exact ((ih (n+1)).differentiate.prodMk hv).postcomp
      (v := fun z : (Pt k →L[ℝ] ℝ) × Pt k => z.1 z.2) (by fun_prop)

/-- Extract on a ball containing the dilated sphere in its interior.
Rescaling back commutes with restricting to the original sphere and
taking any number of angular derivatives. -/
theorem extractWords (hs : ∀ i, Smooth (u i)) (he : ∀ i, Energy M (u i)) :
    ∃ (s : ℕ → ℕ) (g : Fn k), StrictMono s ∧ Smooth g ∧ WordLimit (u ∘ s) g := by
  let r : Pt k → Pt k := fun p => Real.sqrt (3/2) • p
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  obtain ⟨C,hC⟩ := (shell_compact k).exists_bound_of_continuousOn hr.continuous.continuousOn
  let K := Metric.closedBall (0 : Pt k) (C+1)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hm (p : Pt k) (hp : p ∈ shell k) : r p ∈ interior K := by
    apply Metric.ball_subset_interior_closedBall
    rw [Metric.mem_ball, dist_zero_right]
    exact (hC p hp).trans_lt (lt_add_one _)
  let f (i : ℕ) : Fn k := Angular.extend Angular.cutoff (u i)
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) := (Angular.cutoff_weight.extend (hs i)).diff
  have hb (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ K, ‖iteratedFDeriv ℝ n (f i) p‖ ≤ B :=
    Submission.Lib.CliffordElliptic.UJ.bound
      (extensionBounds hk hs he n Angular.cutoff_weight []) n le_rfl
  choose B _ hB using hb
  obtain ⟨s,G,hsm,ht⟩ := extractJets hk (convex_closedBall _ _) hf (M := B)
    (fun j => Eventually.of_forall (hB j))
  obtain ⟨g,hg,hg'⟩ := smoothLimit (P := f ∘ s) (G := G) isOpen_interior
    (fun _ => hf _) (fun j => (ht j).mono interior_subset)
  have hgd (p : Pt k) (hp : p ∈ shell k) : ContDiffAt ℝ ∞ g (r p) :=
    hg.contDiffAt (isOpen_interior.mem_nhds (hm p hp))
  refine ⟨s,g ∘ r,hsm,fun p hp => (hgd p hp).comp p hr.contDiffAt,?_⟩
  intro I t ht' p hp x hx hx'
  have hu (n : ℕ) : JetTendsto n atTop (fun i => f (s (t i))) g (r ∘ x) (r p) := by
    refine JetTendsto.of_uniform (s := interior K)
      (Eventually.of_forall fun i => (hf _).contDiffAt) (hgd p hp) (fun j _ => ?_) ?_
    · exact fun V hV => ht'.eventually (((ht j).mono interior_subset).congr_right (hg' j) V hV)
    · exact tendsto_nhdsWithin_iff.mpr ⟨(hr.continuous.tendsto p).comp hx',
        Eventually.of_forall fun i => hm _ (hx i)⟩
  have hj (n : ℕ) : JetTendsto n atTop (fun i => f (s (t i)) ∘ r) (g ∘ r) x p :=
    (hu n).comp (JetTendsto.fixed hx' hr.contDiffAt (Eventually.of_forall fun _ => hr.contDiffAt))
  apply (wordJets hx' hj I 0).value.congr'
  refine Eventually.of_forall fun i => word_congr (fun _ _ => ((hf _).comp hr).contDiffAt)
    (hs (s (t i))) (fun _ hy => Angular.rescale hy) I _ (hx i)

theorem exchange_shell (p : Pt k) (hp : p ∈ shell k) :
    Sum.elim (exchange (foot p)) (axial p) ∈ shell k := by
  unfold shell at hp ⊢
  simp [dot, Index, Fintype.sum_sum_type, Fin.sum_univ_four, exchange, axial, foot] at hp ⊢
  linarith

theorem WordLimit.unit (h : WordLimit u g) (hg : Smooth g)
    (hu : ∀ i, UnitBall (u i)) : UnitBall g := by
  have hv (p : Pt k) (hp : p ∈ shell k) : Tendsto (fun i => u i p) atTop (𝓝 (g p)) :=
    (h []).atPoint p hp
  refine ⟨hg,⟨?_,?_⟩,?_⟩
  · intro p hp q hq he hf
    exact tendsto_nhds_unique (hv p hp) ((hv q hq).congr' (Eventually.of_forall fun i =>
      ((hu i).2.1.1 p hp q hq he hf).symm))
  · intro p hp
    exact tendsto_nhds_unique (hv _ (exchange_shell p hp))
      ((hv p hp).neg.congr' (Eventually.of_forall fun i => ((hu i).2.1.2 p hp).symm))
  · intro I hI p hp
    exact le_of_tendsto ((h I).atPoint p hp).abs
      (Eventually.of_forall fun i => (hu i).2.2 I hI p hp)

theorem WordLimit.edge (h : WordLimit u g) (hg : Smooth g)
    (hu : ∀ i, Edge (u i)) : Edge g := by
  let S := {I : List (Spin k) | I.length ≤ 2*k+20}
  have hs : S.Finite := List.finite_length_le _ _
  have := hs.fintype
  have hI : ∃ᶠ i in atTop, ∃ I : S, ∃ p ∈ shell k, |word I.val (u i) p| = 1 := by
    apply Eventually.frequently
    refine Eventually.of_forall fun i => ?_
    obtain ⟨I,hI,hw⟩ := (hu i).2
    exact ⟨⟨I,hI⟩,hw⟩
  obtain ⟨I,hi⟩ := frequently_exists.mp hI
  obtain ⟨s,hs',hp⟩ := extraction_of_frequently_atTop hi
  choose x hx hx' using hp
  obtain ⟨p,hp,t,ht,ht'⟩ := (shell_compact k).tendsto_subseq hx
  have hv := h I (s ∘ t) (hs'.comp ht).tendsto_atTop p hp (x ∘ t) (fun i => hx _) ht'
  refine ⟨h.unit hg (fun i => (hu i).1), I, I.property, p, hp, ?_⟩
  exact tendsto_nhds_unique hv.abs
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hx' (t i)).symm))

end Submission.Obl.Clifford__roundCompactness
