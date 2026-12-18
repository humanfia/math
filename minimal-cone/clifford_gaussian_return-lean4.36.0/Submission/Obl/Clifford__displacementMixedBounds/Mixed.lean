import Submission.Lib.CliffordElliptic

/-! # Families with bounds on every spatial derivative and finitely many time derivatives

Each family member is based at the origin. All regularity hypotheses
are germ conditions, permitting different neighborhoods. -/
open Filter Set Metric
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordElliptic
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementMixedBounds.Parabolic

variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def time (u : I → E × ℝ → F) (i : I) (p : E × ℝ) := fderiv ℝ (u i) p (0,1)
def space (u : I → E × ℝ → F) (i : I) (x : E) := u i (x,0)

structure Spatial (u : I → E × ℝ → F) : Prop where
  sm : ∀ i, ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ (u i) p
  bounds : ∀ n : ℕ, UJ {0} n (space u)

def Mixed (n : ℕ) (u : I → E × ℝ → F) := ∀ k ≤ n, Spatial (time^[k] u)

variable {u u' : I → E × ℝ → F} {v : I → E × ℝ → G} {n : ℕ}

theorem Mixed.base (hu : Mixed n u) : Spatial u := hu 0 (Nat.zero_le _)

theorem Mixed.mono (hu : Mixed n u) {m : ℕ} (h : m ≤ n) : Mixed m u :=
  fun k hk => hu k (hk.trans h)

theorem Mixed.time (hu : Mixed (n+1) u) : Mixed n (Parabolic.time u) := by
  intro k hk
  simpa only [Function.iterate_succ_apply] using hu (k+1) (Nat.succ_le_succ hk)

theorem Mixed.step (hs : Spatial u) (ht : Mixed n (Parabolic.time u)) : Mixed (n+1) u := by
  rintro (_|k) hk
  · exact hs
  · rw [Function.iterate_succ_apply]
    exact ht k (Nat.le_of_succ_le_succ hk)

theorem Spatial.start (h : Spatial u) : Mixed 0 u := by
  intro k hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  exact h

theorem Spatial.congr (h : Spatial u) (he : ∀ i, u' i =ᶠ[𝓝 0] u i) : Spatial u' := by
  refine ⟨fun i => ?_,fun n => (h.bounds n).congr ?_⟩
  · filter_upwards [h.sm i,(he i).eventually_nhds] with x hx hh using hx.congr_of_eventuallyEq hh
  · rintro i x (rfl : x = 0)
    exact (he i).comp_tendsto (show Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 0) (𝓝 0) from
      tendsto_id.prodMk_nhds tendsto_const_nhds)

theorem Mixed.congr (h : Mixed n u) (he : ∀ i, u' i =ᶠ[𝓝 0] u i) : Mixed n u' := by
  induction n generalizing u u' with
  | zero => exact (h.base.congr he).start
  | succ n ih =>
    apply Mixed.step (h.base.congr he)
    exact ih h.time fun i => ((he i).fderiv (𝕜 := ℝ)).mono
      fun _ hh => DFunLike.congr_fun hh (0,1)

theorem Spatial.pair (h : Spatial u) (h' : Spatial v) :
    Spatial (fun i p => (u i p,v i p)) := by
  refine ⟨fun i => ?_,fun n => (h.bounds n).pair (h'.bounds n)⟩
  filter_upwards [h.sm i,h'.sm i] with x hx hy using hx.prodMk hy

theorem Mixed.pair (h : Mixed n u) (h' : Mixed n v) : Mixed n (fun i p => (u i p,v i p)) := by
  induction n generalizing u v with
  | zero => exact (h.base.pair h'.base).start
  | succ n ih =>
    apply Mixed.step (h.base.pair h'.base)
    apply (ih h.time h'.time).congr
    intro i
    filter_upwards [h.base.sm i,h'.base.sm i] with x hx hy
    exact DFunLike.congr_fun (((hx.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hy.differentiableAt (by simp)).hasFDerivAt).fderiv) _

theorem Spatial.bounded (h : Spatial u) :
    ∃ B : ℝ, ∀ i, u i 0 ∈ closedBall 0 B := by
  obtain ⟨B,_,hb⟩ := UJ.bound (h.bounds 0) 0 le_rfl
  refine ⟨B,fun i => ?_⟩
  rw [mem_closedBall,dist_zero_right]
  simpa only [norm_iteratedFDeriv_zero] using! hb i 0 rfl

theorem Spatial.comp {B : F → G} {D : Set F} (h : Spatial u)
    (hd : IsCompact D) (hb : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ B y)
    (hm : ∀ i, u i 0 ∈ D) : Spatial (fun i => B ∘ u i) := by
  refine ⟨fun i => ?_,fun n => ?_⟩
  · have ht := (h.sm i).self_of_nhds.continuousAt
    filter_upwards [ht.eventually (hb _ (hm i)),h.sm i] with p hp hu using hp.comp p hu
  · have hi := UJ.fixed I n hd (p := B) (fun x hx => (hb x hx).self_of_nhds)
    have hh := UJ.comp (h.bounds n) hi (by rintro i x (rfl : x = 0); exact hm i)
    exact hh

theorem Mixed.comp [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {B : F → G}
    {D : Set F} (h : Mixed n u) (hd : IsCompact D)
    (hb : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ B y)
    (hm : ∀ i, u i 0 ∈ D) : Mixed n (fun i => B ∘ u i) := by
  induction n generalizing F G with
  | zero => exact (h.base.comp hd hb hm).start
  | succ n ih =>
    apply Mixed.step (h.base.comp hd hb hm)
    have hB : Mixed n (fun i => fderiv ℝ B ∘ u i) :=
      ih (h.mono (Nat.le_succ n)) hd
        (fun x hx => (hb x hx).mono fun _ hy => deriv_smooth hy) hm
    have hP := hB.pair h.time
    obtain ⟨R,hR⟩ := hP.base.bounded
    let eval : (F →L[ℝ] G) × F → G := fun x => x.1 x.2
    have he : ContDiff ℝ ∞ eval := contDiff_fst.clm_apply contDiff_snd
    have hg := ih hP (isCompact_closedBall ..) (B := eval)
      (fun _ _ => Eventually.of_forall fun _ => he.contDiffAt) hR
    apply hg.congr
    intro i
    have ht := (h.base.sm i).self_of_nhds.continuousAt
    filter_upwards [h.base.sm i,ht.eventually (hb _ (hm i))] with x hx hy
    exact DFunLike.congr_fun (fderiv_comp x (hy.differentiableAt (by simp))
      (hx.differentiableAt (by simp))) _

theorem Mixed.post [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {B : F → G}
    (h : Mixed n u) (hb : ContDiff ℝ ∞ B) : Mixed n (fun i => B ∘ u i) := by
  obtain ⟨R,hR⟩ := h.base.bounded
  exact h.comp (isCompact_closedBall ..) (fun _ _ => Eventually.of_forall fun _ =>
    hb.contDiffAt) hR

def dx (u : I → E × ℝ → F) (i : I) (p : E × ℝ) :=
  (fderiv ℝ (u i) p).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem dx_cut (i : I) (p : E × ℝ) (h : ContDiffAt ℝ ∞ (u i) p) :
    dx u i p = fderiv ℝ (fun x => u i (x,p.2)) p.1 := by
  have h₁ : HasFDerivAt (fun x : E => (x,p.2)) (ContinuousLinearMap.inl ℝ E ℝ) p.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp p.1 h₁).fderiv.symm

theorem Spatial.dx (h : Spatial u) : Spatial (Parabolic.dx u) := by
  constructor
  · intro i
    filter_upwards [h.sm i] with y hy
    exact (deriv_smooth hy).clm_comp contDiffAt_const
  intro j
  apply ((h.bounds (j+1)).diff le_rfl).congr
  rintro i x (rfl : x = 0)
  have ht : Tendsto (fun x : E => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (ht.eventually (h.sm i)).mono fun _ hy => dx_cut i _ hy

theorem time_dx (i : I) (p : E × ℝ) (h : ContDiffAt ℝ ∞ (u i) p) :
    time (dx u) i p = dx (time u) i p := by
  have hd := ((deriv_smooth h).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hd.clm_comp (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.inl ℝ E ℝ) p)).fderiv
  have h₂ := (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0,1) : E × ℝ) p)).fderiv
  ext x
  unfold time dx
  dsimp only
  rw [h₁,h₂]
  simp
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

theorem Mixed.dx (h : Mixed n u) : Mixed n (Parabolic.dx u) := by
  induction n generalizing u with
  | zero => exact h.base.dx.start
  | succ n ih =>
    apply Mixed.step h.base.dx
    exact (ih h.time).congr fun i => (h.base.sm i).mono fun _ hp => time_dx i _ hp

def join (p : (E →L[ℝ] F) × F) : (E × ℝ) →L[ℝ] F :=
  p.1.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight p.2

theorem join_sm : ContDiff ℝ ∞ (join (E := E) (F := F)) := by
  have hb : ContDiff ℝ ∞ (ContinuousLinearMap.smulRightL ℝ (E × ℝ) F
      (ContinuousLinearMap.snd ℝ E ℝ)) := ContinuousLinearMap.contDiff _
  exact (contDiff_fst.clm_comp contDiff_const).add (hb.comp contDiff_snd)

theorem join_eq (u : I → E × ℝ → F) (i : I) (p : E × ℝ) :
    join (dx u i p,time u i p) = fderiv ℝ (u i) p := by
  apply ContinuousLinearMap.ext
  rintro ⟨v,t⟩
  change fderiv ℝ (u i) p (v,0) + t • fderiv ℝ (u i) p (0,1) = _
  rw [← map_smul,← map_add]
  simp

theorem Mixed.derivative [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Mixed (n+1) u) :
    Mixed n (fun i => fderiv ℝ (u i)) := by
  have hj := (((h.mono (Nat.le_succ n)).dx).pair h.time).post join_sm
  exact hj.congr fun i => Eventually.of_forall fun p => (join_eq u i p).symm

theorem Mixed.full [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Mixed n u) :
    UJ {0} n u := by
  induction n generalizing F with
  | zero =>
    refine ⟨fun i x hx => ?_,fun j hj => ?_⟩
    · obtain rfl : x = 0 := hx
      exact (h.base.sm i).self_of_nhds
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    obtain ⟨B,hB,hb⟩ := (h.base.bounds 0).bd 0 le_rfl
    refine ⟨B,hB,?_⟩
    rintro i x (rfl : x = 0)
    simpa only [norm_iteratedFDeriv_zero] using! hb i 0 rfl
  | succ n ih =>
    have hl := ih (h.mono (Nat.le_succ n))
    have hd := ih h.derivative
    refine ⟨hl.sm,fun j hj => ?_⟩
    cases j with
    | zero => exact hl.bd 0 (Nat.zero_le _)
    | succ j =>
      obtain ⟨C,hC,hb⟩ := hd.bd j (by omega)
      exact ⟨C,hC,fun i x hx => by rw [← norm_iteratedFDeriv_fderiv]; exact hb i x hx⟩

theorem parameter {S : Set F} (hS : IsCompact S) (p : I → F) (hp : ∀ i, p i ∈ S)
    (n : ℕ) : Mixed n (fun i (_ : E × ℝ) => p i) := by
  have hs : Spatial (fun i (_ : E × ℝ) => p i) :=
    ⟨fun _ => Eventually.of_forall fun _ => contDiffAt_const,
      fun m => UJ.param {0} m hS hp⟩
  induction n generalizing S p with
  | zero => exact hs.start
  | succ n ih =>
    apply Mixed.step hs
    have h0 : Mixed n (fun _ : I => fun _ : E × ℝ => (0:F)) :=
      ih (isCompact_singleton (x := (0:F))) (fun _ => 0) (fun _ => rfl)
        ⟨fun _ => Eventually.of_forall fun _ => contDiffAt_const,
          fun m => UJ.param {0} m isCompact_singleton (fun _ => rfl)⟩
    exact h0.congr fun _ => Eventually.of_forall fun _ => by simp [time]

theorem identity (I E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Mixed n (fun _ : I => id (α := E × ℝ)) := by
  have hs : Spatial (fun _ : I => id (α := E × ℝ)) :=
    ⟨fun _ => Eventually.of_forall fun _ => contDiffAt_id,
      fun m => UJ.fixed I m isCompact_singleton (p := fun x => (x,(0:ℝ)))
        (fun _ _ => contDiffAt_id.prodMk contDiffAt_const)⟩
  cases n with
  | zero => exact hs.start
  | succ n =>
    apply Mixed.step hs
    apply (parameter (E := E) isCompact_singleton (fun _ : I => ((0,1) : E × ℝ))
      (fun _ => rfl) n).congr
    exact fun _ => Eventually.of_forall fun _ => by simp [time]

end Submission.Obl.Clifford__displacementMixedBounds.Parabolic
