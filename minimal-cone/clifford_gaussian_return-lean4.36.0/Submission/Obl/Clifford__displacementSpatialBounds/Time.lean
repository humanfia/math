import Submission.Obl.Clifford__displacementSpatialBounds.Localize

/-! # Differentiating spatial tests in time -/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordJacobi
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementSpatialBounds.Flow

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E × ℝ → ℝ} {x : E} {s : ℝ} {n : ℕ}

def cut {F : Type} (u : E × ℝ → F) (s : ℝ) (x : E) := u (x,s)
def dt (u : E × ℝ → ℝ) : E × ℝ → ℝ := dir (0,1) u

def Germ (u : E × ℝ → ℝ) (x : E) (s : ℝ) :=
  ∀ᶠ p in 𝓝 (x,s), ContDiffAt ℝ ∞ u p

theorem cut_sm (h : ContDiffAt ℝ ∞ u (x,s)) : ContDiffAt ℝ ∞ (cut u s) x :=
  h.comp (f := fun y : E => (y,s)) x (contDiffAt_id.prodMk contDiffAt_const)

theorem Germ.cut_near (h : Germ u x s) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (cut u s) y :=
  ((continuous_id.continuousAt.prodMk_nhds continuousAt_const).eventually h).mono
    fun _ h' => cut_sm h'

theorem Germ.diff (h : Germ u x s) (e : E × ℝ) : Germ (dir e u) x s :=
  h.mono fun _ hy => dir_smooth hy e

theorem cut_dir (h : ContDiffAt ℝ ∞ u (x,s)) (e : E) :
    dir e (cut u s) x = dir (e,0) u (x,s) := by
  have hp := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const s x)
  unfold dir cut
  rw [show (fun x : E => u (x,s)) = u ∘ (fun y : E => (id y,s)) from rfl,
    ((h.differentiableAt (by simp)).hasFDerivAt.comp x hp).fderiv]
  rfl

theorem jet_cut_succ (h : Germ u x s) (z : Fin (n+1) → E) :
    compJet z (cut u s) x =
      compJet (Fin.init z) (cut (dir (z (Fin.last n),0) u) s) x := by
  rw [jet_succ h.cut_near.self_of_nhds z]
  have he : dir (z (Fin.last n)) (cut u s) =ᶠ[𝓝 x] cut (dir (z (Fin.last n),0) u) s := by
    have ht : Tendsto (fun y : E => (y,s)) (𝓝 x) (𝓝 (x,s)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (ht.eventually h).mono fun _ hy => cut_dir hy _
  unfold compJet
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]

theorem jet_smooth (h : Germ u x s) (z : Fin n → E) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => compJet z (cut u p.2) p.1) (x,s) := by
  induction n generalizing u with
  | zero =>
    simp only [compJet,iteratedFDeriv_zero_apply]
    exact h.self_of_nhds
  | succ n ih =>
    apply (ih (h.diff (z (Fin.last n),0)) (Fin.init z)).congr_of_eventuallyEq
    exact h.eventually_nhds.mono fun _ hy => jet_cut_succ hy z

theorem jet_time (h : Germ u x s) (z : Fin n → E) :
    HasDerivAt (fun t => compJet z (cut u t) x) (compJet z (cut (dt u) s) x) s := by
  induction n generalizing u with
  | zero =>
    simp only [compJet,iteratedFDeriv_zero_apply]
    have hp := (hasDerivAt_const s x).prodMk (hasDerivAt_id' s)
    exact (h.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hp
  | succ n ih =>
    let e := (z (Fin.last n),(0:ℝ))
    have hv : Germ (dt u) x s := h.diff _
    have he : cut (dir e (dt u)) s =ᶠ[𝓝 x] cut (dt (dir e u)) s := by
      have ht : Tendsto (fun y : E => (y,s)) (𝓝 x) (𝓝 (x,s)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      exact (ht.eventually h).mono fun _ hy => commute hy e (0,1)
    rw [jet_cut_succ hv z]
    have hh : compJet (Fin.init z) (cut (dir e (dt u)) s) x =
        compJet (Fin.init z) (cut (dt (dir e u)) s) x := by
      unfold compJet
      rw [(he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
    rw [hh]
    apply (ih (h.diff e) (Fin.init z)).congr_of_eventuallyEq
    have ht : Tendsto (fun t : ℝ => (x,t)) (𝓝 s) (𝓝 (x,s)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ht.eventually h.eventually_nhds).mono fun _ hy => jet_cut_succ hy z

theorem squares_smooth (h : Germ u x s) (S : Finset (Fin n → E)) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => squares S (cut u p.2) p.1) (x,s) :=
  ContDiffAt.sum fun z _ => (jet_smooth h z).pow 2

theorem squares_time (h : Germ u x s) (S : Finset (Fin n → E)) :
    HasDerivAt (fun t => squares S (cut u t) x) (velocitySum S (cut u s) (cut (dt u) s) x) s := by
  unfold squares velocitySum
  apply HasDerivAt.fun_sum
  intro z _
  simpa using! (jet_time h z).pow 2

variable {φ : E × ℝ → ℝ}
def change (φ : E × ℝ → ℝ) (p : E × ℝ) := 2 * φ p * dt φ p
def evaluate (T : Finset (Fin (n+1) → E)) (S : Finset (Fin n → E)) (t : ℝ)
    (φ u : E × ℝ → ℝ) (p : E × ℝ) := test T S t (cut φ p.2) (cut u p.2) p.1

theorem test_sm (h : Germ u x s) (hf : ContDiffAt ℝ ∞ φ (x,s))
    (T : Finset (Fin (n+1) → E)) (S : Finset (Fin n → E)) (t : ℝ) :
    ContDiffAt ℝ ∞ (evaluate T S t φ u) (x,s) :=
  ((hf.mul hf).mul (squares_smooth h T)).add (contDiffAt_const.mul (squares_smooth h S))

theorem test_time (h : Germ u x s) (hf : ContDiffAt ℝ ∞ φ (x,s))
    (T : Finset (Fin (n+1) → E)) (S : Finset (Fin n → E)) (t : ℝ) :
    HasDerivAt (fun r => evaluate T S t φ u (x,r))
      (testSpeed T S t (cut φ s) (cut (change φ) s) (cut u s) (cut (dt u) s) x) s := by
  have hφ : HasDerivAt (fun r => φ (x,r)) (dt φ (x,s)) s :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s x).prodMk (hasDerivAt_id' s))
  have hh := ((hφ.pow 2).mul (squares_time h T)).add ((squares_time h S).const_mul t)
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,sq] using! hh

end Submission.Obl.Clifford__displacementSpatialBounds.Flow
