import Mathlib.Analysis.Complex.OpenMapping
import Submission.Lemniscate
import Submission.RootContinuation

open Polynomial Set Topology
open scoped unitInterval

namespace Submission.LemniscateContinuation

open Lemniscate RootContinuation

noncomputable section

/-- A polynomial closed-disk preimage is connected once its boundary
equipotential is connected. Roots are continued through the disk without
requiring the intermediate values to be regular. -/
theorem isConnected_lemniscate_of_boundary
    (p : ℂ[X]) (R : ℝ) (hR : 0 < R) (hp : p.natDegree ≠ 0)
    (hboundary : IsConnected {z : ℂ | ‖p.eval z‖ = R}) :
    IsConnected {z : ℂ | ‖p.eval z‖ ≤ R} := by
  let K : Set ℂ := {z : ℂ | ‖p.eval z‖ ≤ R}
  let B : Set ℂ := {z : ℂ | ‖p.eval z‖ = R}
  have hdegree : 0 < p.degree :=
    natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hp)
  have hKcompact : IsCompact K := by
    simpa only [K] using isCompact_lemniscate p R hdegree
  have hopen : IsOpenMap p.eval :=
    (p.isOpenQuotientMap_eval hp).isOpenMap
  have hconnect :
      ∀ x : ℂ, x ∈ K →
        ∃ b : ℂ, b ∈ B ∧ b ∈ connectedComponentIn K x := by
    intro x hx
    let target : I → ℂ :=
      fun t ↦ (1 - (t : ℝ)) • (R : ℂ) + (t : ℝ) • p.eval x
    have htarget_cont : Continuous target := by
      dsimp only [target]
      fun_prop
    have htarget_norm (t : I) : ‖target t‖ ≤ R := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hxR : ‖p.eval x‖ ≤ R := hx
      calc
        ‖target t‖ ≤
            ‖(1 - (t : ℝ)) • (R : ℂ)‖ +
              ‖(t : ℝ) • p.eval x‖ :=
          norm_add_le _ _
        _ = (1 - (t : ℝ)) * R + (t : ℝ) * ‖p.eval x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1),
            Complex.norm_real, Real.norm_of_nonneg hR.le]
        _ ≤ R := by nlinarith
    let q : I → ℂ[X] := fun t ↦ p - C (target t)
    have hq_eval (t : I) (z : ℂ) :
        (q t).eval z = p.eval z - target t := by
      simp [q]
    have hrootSetClosed :
        IsClosed {u : I × ℂ | (q u.1).eval u.2 = 0} := by
      have hpcont : Continuous fun u : I × ℂ ↦ p.eval u.2 :=
        p.continuous.comp continuous_snd
      have htcont : Continuous fun u : I × ℂ ↦ target u.1 :=
        htarget_cont.comp continuous_fst
      rw [show {u : I × ℂ | (q u.1).eval u.2 = 0} =
          {u : I × ℂ | p.eval u.2 - target u.1 = 0} by
        ext u
        simp only [hq_eval]]
      exact isClosed_eq (hpcont.sub htcont) continuous_const
    have hrootSetSubset :
        {u : I × ℂ | (q u.1).eval u.2 = 0} ⊆
          Set.univ ×ˢ K := by
      intro u hu
      refine ⟨mem_univ _, ?_⟩
      change ‖p.eval u.2‖ ≤ R
      have heq : p.eval u.2 = target u.1 := by
        change (q u.1).eval u.2 = 0 at hu
        rw [hq_eval] at hu
        exact sub_eq_zero.mp hu
      rw [heq]
      exact htarget_norm u.1
    have hrootCompact :
        IsCompact {u : I × ℂ | (q u.1).eval u.2 = 0} :=
      (isCompact_univ.prod hKcompact).of_isClosed_subset
        hrootSetClosed hrootSetSubset
    letI : CompactSpace (RootSpace q) :=
      isCompact_iff_compactSpace.mp hrootCompact
    have hrootOpen : IsOpenMap (rootTime (q := q)) := by
      apply isOpenMap_rootTime_of_eventually_exists_root_near
      intro r ε hε
      have hballOpen : IsOpen (Metric.ball (rootValue r) ε) :=
        Metric.isOpen_ball
      have himageOpen :
          IsOpen (p.eval '' Metric.ball (rootValue r) ε) :=
        hopen _ hballOpen
      have htarget_mem :
          target (rootTime r) ∈
            p.eval '' Metric.ball (rootValue r) ε := by
        refine ⟨rootValue r, Metric.mem_ball_self hε, ?_⟩
        have hr := r.2
        change (q (rootTime r)).eval (rootValue r) = 0 at hr
        rw [hq_eval] at hr
        exact sub_eq_zero.mp hr
      have heventually :
          ∀ᶠ t in 𝓝 (rootTime r),
            target t ∈ p.eval '' Metric.ball (rootValue r) ε :=
        htarget_cont.continuousAt.eventually_mem
          (himageOpen.mem_nhds htarget_mem)
      filter_upwards [heventually] with t ht
      rcases ht with ⟨z, hzball, hzeq⟩
      refine ⟨z, ?_, hzball⟩
      rw [hq_eval]
      change p.eval z = target t at hzeq
      exact sub_eq_zero.mpr hzeq
    let rootX : RootSpace q :=
      ⟨((1 : I), x), by
        rw [hq_eval]
        simp [target]⟩
    obtain ⟨rootB, hrootBcomponent, hrootBtime⟩ :=
      connectedComponent_meets_zero hrootOpen rootX
    let S : Set ℂ :=
      rootValue '' connectedComponent rootX
    have hSconnected : IsConnected S :=
      isConnected_connectedComponent.image rootValue
        continuous_rootValue.continuousOn
    have hxS : x ∈ S := by
      refine ⟨rootX, mem_connectedComponent, ?_⟩
      rfl
    have hrootBS : rootValue rootB ∈ S :=
      ⟨rootB, hrootBcomponent, rfl⟩
    have hSK : S ⊆ K := by
      rintro z ⟨r, -, rfl⟩
      change ‖p.eval (rootValue r)‖ ≤ R
      have hr := r.2
      change (q (rootTime r)).eval (rootValue r) = 0 at hr
      rw [hq_eval] at hr
      rw [sub_eq_zero.mp hr]
      exact htarget_norm (rootTime r)
    refine ⟨rootValue rootB, ?_, ?_⟩
    · change ‖p.eval (rootValue rootB)‖ = R
      have hr := rootB.2
      change
        (q (rootTime rootB)).eval (rootValue rootB) = 0 at hr
      rw [hq_eval] at hr
      have heval : p.eval (rootValue rootB) = (R : ℂ) := by
        rw [sub_eq_zero.mp hr, hrootBtime]
        simp [target]
      rw [heval, Complex.norm_real, Real.norm_of_nonneg hR.le]
    · exact
        (hSconnected.2.subset_connectedComponentIn hxS hSK) hrootBS
  obtain ⟨b₀, hb₀eval⟩ :=
    (p.isOpenQuotientMap_eval hp).surjective (R : ℂ)
  change p.eval b₀ = (R : ℂ) at hb₀eval
  have hb₀B : b₀ ∈ B := by
    change ‖p.eval b₀‖ = R
    rw [hb₀eval, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hb₀K : b₀ ∈ K := by
    exact hb₀B.le
  have hBK : B ⊆ K := fun _ hz ↦ hz.le
  have hboundary' : IsConnected B := by
    simpa only [B] using hboundary
  have hBcomponent :
      B ⊆ connectedComponentIn K b₀ :=
    hboundary'.2.subset_connectedComponentIn hb₀B hBK
  have hKcomponent :
      K ⊆ connectedComponentIn K b₀ := by
    intro x hx
    obtain ⟨b, hbB, hbcomp⟩ := hconnect x hx
    have hbcomp₀ := hBcomponent hbB
    have hxb :
        connectedComponentIn K x = connectedComponentIn K b :=
      connectedComponentIn_eq hbcomp
    have h₀b :
        connectedComponentIn K b₀ = connectedComponentIn K b :=
      connectedComponentIn_eq hbcomp₀
    rw [h₀b, ← hxb]
    exact mem_connectedComponentIn hx
  have heq : connectedComponentIn K b₀ = K :=
    (connectedComponentIn_subset K b₀).antisymm hKcomponent
  change IsConnected K
  rw [← heq]
  exact isConnected_connectedComponentIn_iff.mpr hb₀K

end

end Submission.LemniscateContinuation
