import Submission.Lib.CliffordStationary.Defect

/-! # Strict finite inequalities without equation residuals

In one finite problem every requested kernel comparison supplies its own
finite test vector as input. The only unknowns are finitely many rationals.
Clipping an entry to its prescribed interval allows boxes of zero width.
-/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordSamples Set Filter
open scoped ContDiff Topology Classical
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStationary

/-- Test one particular finite array describing a potential Jacobi field. -/
structure Comparison (W : Challenge → Window) where
  d : Challenge
  v : CliffordSamples.Vector d.bounds (windowGrid d (W d))
  large : d.size ≤ |extend v d.point.1 []|

abbrev Demand (W : Challenge → Window) := Test ⊕ Comparison W

variable {W : Challenge → Window} {B : Budget} {G : Grid} {A : Data}

def loss (B : Budget) (A : Data) : Demand W → ℝ
  | .inl (.inl t) => error B A t
  | .inl (.inr q) => 1 - (B q.1 [] : ℝ) * margin q.1 (A q.1)
  | .inr u => ∏ i ∈ (W u.d).tests,
      max ((W u.d).gap - score u.d A (extend u.v) i) 0

theorem loss_cont (B : Budget) (k : Demand W) : Continuous (fun A => loss B A k) := by
  rcases k with (t | q) | u
  · exact error_cont B t
  · exact continuous_const.sub (continuous_const.mul
      ((continuous_margin _).comp (continuous_apply _)))
  · exact continuous_finsetProd _ fun i _ =>
      (continuous_const.sub (score_cont_left _ _ _)).max continuous_const

theorem loss_comparison (B : Budget) (A : Data) (u : Comparison W) :
    loss B A (.inr u) ≤ 0 ↔ ∃ i ∈ (W u.d).tests,
      (W u.d).gap ≤ score u.d A (extend u.v) i := by
  have hn : 0 ≤ loss B A (.inr u) := Finset.prod_nonneg fun _ _ => le_max_right _ _
  rw [show loss B A (.inr u) ≤ 0 ↔ loss B A (.inr u) = 0 from ⟨fun h => h.antisymm hn,Eq.le⟩,
    loss,Finset.prod_eq_zero_iff]
  simp only [max_eq_right_iff,sub_nonpos]

def relevant : Demand W → Grid
  | .inl t => keys t
  | .inr u => windowGrid u.d (W u.d)

def required (x : X) (S : Finset (Demand W)) := insert ((x,(1 : ℝ)),[]) (S.biUnion relevant)

theorem loss_restrict (h : A ∈ box B) {k : Demand W} (hg : relevant k ⊆ G) :
    loss B (extend (restrict G h)) k = loss B A k := by
  rcases k with (t | q) | u
  · exact same_error h hg
  · have ha := third_agrees (p := q.1) h hg
    simp only [loss,margin,ha [] (by simp),match_gradient ha]
  · rw [loss,loss]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [same_score_left (d := u.d) (W := W u.d) h hg hi]

def clip (B : Budget) (G : Grid) (r : G → ℝ) : CliffordSamples.Vector B G :=
  fun i => projIcc _ _ (neg_le_self (B i.val.1 i.val.2).coe_nonneg) (r i)

theorem clip_cont (B : Budget) (G : Grid) : Continuous (fun r => extend (clip B G r)) := by
  refine continuous_pi fun p => continuous_pi fun w => ?_
  delta extend
  by_cases h : (p,w) ∈ G
  · simp only [dite_eq_left h]
    exact continuous_subtype_val.comp (continuous_projIcc.comp (continuous_apply _))
  · simp only [dite_eq_right h]
    exact continuous_const

theorem clip_eq (G : Grid) (h : A ∈ box B) :
    clip B G (fun i => A i.val.1 i.val.2) = restrict G h := by
  funext i
  exact projIcc_of_mem _ (abs_le.mp (h _ _))

def trial (x : X) (B : Budget) (W : Challenge → Window)
    (S : Finset (Demand W)) (ε : ℝ) : Prop :=
  ∃ r : required x S → ℚ, let A := extend (clip B (required x S) fun i => (r i : ℝ))
                          |A (x,1) []| < ε ∧ ∀ k ∈ S, loss B A k < ε

theorem trial_of_exact (x : X) (h : A ∈ box B) (hx : A (x,1) [] = 0)
    (hl : ∀ k : Demand W, loss B A k ≤ 0) (S : Finset (Demand W)) (ε : ℝ) (hε : 0 < ε) :
    trial x B W S ε := by
  let G := required x S
  let r₀ : G → ℝ := fun i => A i.val.1 i.val.2
  let f := fun r => extend (clip B G r)
  have hf : Continuous f := clip_cont B G
  have he : f r₀ = extend (restrict G h) := congrArg extend (clip_eq G h)
  have hz : ∀ᶠ r in 𝓝 r₀, |f r (x,1) []| < ε := by
    apply (((entry (x,1) []).comp hf).abs.continuousAt (x := r₀)).eventually
      (gt_mem_nhds _)
    change |f r₀ (x,1) []| < ε
    rwa [he,recover h (show ((x,1),[]) ∈ G from Finset.mem_insert_self _ _),hx,abs_zero]
  have hv : ∀ᶠ r in 𝓝 r₀, ∀ k ∈ S, loss B (f r) k < ε := by
    apply (eventually_all_finset S).mpr
    intro k hk
    apply (((loss_cont B k).comp hf).continuousAt (x := r₀)).eventually (gt_mem_nhds _)
    change loss B (f r₀) k < ε
    have hg : relevant k ⊆ G := fun _ hm =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,hk,hm⟩)
    rw [he,loss_restrict h hg]
    exact (hl k).trans_lt hε
  have hd : DenseRange (fun r : G → ℚ => fun i => (r i : ℝ)) :=
    DenseRange.piMap (f := fun _ : G => fun y : ℚ => (y : ℝ)) fun _ => Rat.denseRange_cast
  obtain ⟨_,⟨r,rfl⟩,hr⟩ :=
    ((mem_closure_iff_frequently.mp (hd r₀)).and_eventually (hz.and hv)).exists
  exact ⟨r,hr⟩
