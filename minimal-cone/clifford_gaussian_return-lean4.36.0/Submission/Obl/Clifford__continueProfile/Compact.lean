import Submission.Obl.Clifford__continueProfile.Edge
import Submission.Obl.Clifford__continueProfile.Extension
import Submission.Obl.Clifford__continueProfile.Nets

-- From x0007 on o002, 024df54, Submission/Obl/Clifford__continueProfile/Compact.lean.
/-! # Compact Banach parameters for bounded signed graphs -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H : Profile} {δ : ℝ} {S : Set Profile} {A : B → Profile}

theorem zero_in_ball (H : Profile) (δ : ℝ) : InBall H δ 0 := by
  refine ⟨⟨contDiffOn_const,?_,?_,?_⟩,?_,?_,?_⟩
  · intro x s _ a _
    simp
  · simp
  · simp
  · simp
  · simp
  · intro j _ p _
    simp

theorem ball_closure (hs : ∀ V ∈ S, InBall H δ V)
    (ha : ∀ a p, p ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry A) (a,p))
    (h0 : ∀ b, A b 0 = 0) (z : S → B) (hz : ∀ f, ∀ p : Pt, 0 ≤ p.2 → A (z f) p = f.val p)
    (b : B) (hb : b ∈ closure (range z)) : InBall H δ (A b) := by
  have closed (Q : B → Prop) (hc : IsClosed {a | Q a}) (hs : ∀ f, Q (z f)) : Q b :=
    closure_minimal (s := range z) (by rintro _ ⟨f,rfl⟩; exact hs f) hc hb
  have eq (f g : B → ℝ) (cf : Continuous f) (cg : Continuous g)
      (h : ∀ x, f (z x) = g (z x)) : f b = g b :=
    closed (fun a => f a = g a) (isClosed_eq cf cg) h
  have c (p : Pt) : Continuous (fun a => A a p) := by
    by_cases he : p = 0
    · simp [he,h0,continuous_const]
    rw [continuous_iff_continuousAt]
    intro a
    exact (ha a p he).continuousAt.comp (f := fun x : B => (x,p))
      (by fun_prop)
  have smooth (a : B) (p : Pt) (hp : p ≠ 0) : ContDiffAt ℝ ∞ (A a) p :=
    (ha a p hp).comp p (f := fun y => (a,y)) (by fun_prop)
  refine ⟨⟨fun p hp => (smooth b p hp).contDiffWithinAt,?_,?_,?_⟩,?_,?_,?_⟩
  · intro x s h a ha'
    refine eq _ _ (c (a • x,a^2*s)) (continuous_const.mul (c (x,s))) ?_
    intro f
    rw [Pi.mul_apply,hz f _ (mul_nonneg (sq_nonneg a) h),hz f _ h]
    exact (hs _ f.property).1.2.1 x s h a ha'
  · intro x y s h hxy
    refine eq _ _ (c (x,s)) (c (y,s)) ?_
    intro f
    rw [hz f _ h,hz f _ h]
    exact (hs _ f.property).1.2.2.1 x y s h hxy
  · intro x s h
    refine eq _ _ (c (swap x,s)) (c (x,s)).neg ?_
    intro f
    rw [Pi.neg_apply,hz f _ h,hz f _ h]
    exact (hs _ f.property).1.2.2.2 x s h
  · intro q hq h r hr
    refine eq _ _ (c (tube H q r)) (continuous_const.mul (c q)) ?_
    intro f
    rw [Pi.mul_apply,hz f (tube H q r) hq.1,hz f q hq.1]
    exact (hs _ f.property).2.1 q hq h r hr
  · intro p hp ne
    by_contra hn
    apply ne
    refine eq _ (fun _ => 0) (c p) continuous_const ?_
    intro f
    rw [hz f p hp]
    by_contra he
    exact hn ((hs _ f.property).2.2.1 p hp he)
  · intro j hj p hp
    have h := section_ne hp
    have cj : Continuous (fun a => iteratedFDeriv ℝ j (A a) p) := by
      rw [continuous_iff_continuousAt]
      intro a
      exact (smooth_jets ha j a p h).continuousAt.comp (f := fun x : B => (x,p))
        (by fun_prop)
    refine closed (fun a => ‖iteratedFDeriv ℝ j (A a) p‖ ≤ 1)
      (isClosed_le cj.norm continuous_const) (fun f => ?_)
    have hf := hs _ f.property
    rw [jet_equal (smooth (z f) p h)
      (hf.1.1.contDiffAt (isOpen_compl_singleton.mem_nhds h)) (hz f) hp.1 j]
    exact hf.2.2.2 j hj p hp

/-- The compact realization requires bounds only on the positive section.
The joint evaluation remains smooth even at the face s = 0. -/
theorem compactGraphs (H : Profile) (δ : ℝ) (S : Set Profile)
    (hs : ∀ V ∈ S, InBall H δ V) (hb : Submission.Lib.CliffordGauge.JetBounds S 0) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
      (A : B → Profile) (K : Set B),
      (∀ (a : B) (p : Point), p ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry A) (a,p)) ∧
      IsCompact K ∧ (∃ b ∈ K, A b = 0) ∧ (∀ b ∈ K, InBall H δ (A b)) ∧
      ∀ V ∈ S, ∃ b ∈ K, Set.EqOn V (A b) {p | 0 ≤ p.2} := by
  have hv : ∀ V ∈ S, Variation V := fun V h => (hs V h).1
  let u : S → Profile := fun f => extend f.val
  have h0 (f : S) : u f 0 = 0 := by
    rw [show u f 0 = f.val 0 from extend_agrees _ _ le_rfl]
    have h := (hv f.val f.property).2.1 0 0 le_rfl 2 (by norm_num)
    rw [smul_zero,mul_zero] at h
    change f.val (0,0) = 0
    linarith
  have hu : AmbientJetBounds u := by
    intro K hk hK j
    obtain ⟨C,hc⟩ := extend_bounds hv hb hk hK j
    exact ⟨C,fun f => hc _ f.property⟩
  obtain ⟨B,i,j,m,A,z,ha,ha0,hz,hf,hk⟩ :=
    realize (fun f => extend_smooth hv hb f.property) hu h0
  have he (f : S) (p : Pt) (hp : 0 ≤ p.2) : A (z f) p = f.val p := by
    rw [hf f]
    exact extend_agrees _ _ hp
  refine ⟨B,i,j,m,A,insert 0 (closure (range z)),ha,hk.insert 0,
    ⟨0,mem_insert _ _,ha0⟩,?_,?_⟩
  · rintro b (rfl|h)
    · rw [ha0]
      exact zero_in_ball _ _
    exact ball_closure hs ha hz z he b h
  · intro V hV
    let f : S := ⟨V,hV⟩
    exact ⟨z f,mem_insert_of_mem _ (subset_closure (mem_range_self f)),
      fun p hp => (he f p hp).symm⟩

end Submission.Obl.Clifford__continueProfile
