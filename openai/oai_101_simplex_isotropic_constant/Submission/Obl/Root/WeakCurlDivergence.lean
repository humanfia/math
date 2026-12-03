import Submission.Obl.Root.GaussianWeakProduct

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

/-- Multiplication of a distributional curl by a bounded H1 coefficient.
Only products of L2 weak derivatives occur on the right. -/
theorem curl_product_identity {A B k : E → ℝ} {K : Fin m → E → ℝ}
    (hA : MemLp A 2 γ) (hB : MemLp B 2 γ) (hk : MemLp k ⊤ γ)
    (hK : ∀ r, MemLp (K r) 2 γ) (hwk : HasWeakGradient k K) (a b : Fin m)
    (hcurl : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, A x*adjointTest b z x ∂γ) = ∫ x, B x*adjointTest a z x ∂γ)
    {z : E → ℝ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    (∫ x, fderiv ℝ z x (e b)*k x*A x ∂γ) +
      (∫ x, (k x*B x)*adjointTest a z x ∂γ) =
      ∫ x, (x b*k x*A x-A x*K b x+B x*K a x)*z x ∂γ := by
  have hzL : MemLp z ⊤ γ := hz.continuous.memLp_of_hasCompactSupport hzc
  have hz2 := hzL.mono_exponent (p := 2) le_top
  have hadj (r : Fin m) : MemLp (adjointTest r z) 2 γ :=
    (contDiff_adjointTest hz r).continuous.memLp_of_hasCompactSupport (hasCompactSupport_adjointTest hzc r)
  have hkA : MemLp (fun x => k x*A x) 2 γ := hk.mul hA
  have hkB : MemLp (fun x => k x*B x) 2 γ := hk.mul hB
  have hdz := (memLp_partial_test hz hzc b).mono_exponent (p := 2) le_top
  have hxk := coordinate_mul_memLp hk b
  have hAxk : Integrable (fun x => (x b*k x*A x)*z x) γ := by
    have hh : MemLp (fun x => x b*k x*z x) 2 γ := hxk.mul hzL
    convert! hh.integrable_mul hA using 1
    funext x
    simp only [Pi.mul_apply]
    ring
  have hAK : Integrable (fun x => (A x*K b x)*z x) γ := by
    have hh : MemLp (fun x => A x*z x) 2 γ := hA.mul hzL
    convert! hh.integrable_mul (hK b) using 1
    funext x
    simp only [Pi.mul_apply]
    ring
  have hBK : Integrable (fun x => (B x*K a x)*z x) γ := by
    have hh : MemLp (fun x => B x*z x) 2 γ := hB.mul hzL
    convert! hh.integrable_mul (hK a) using 1
    funext x
    simp only [Pi.mul_apply]
    ring
  have hflux : Integrable (fun x => fderiv ℝ z x (e b)*k x*A x) γ := by
    convert! hdz.integrable_mul hkA using 1
    funext x
    simp only [Pi.mul_apply]
    ring
  have hh := curl_h1_testing hA hB a b hcurl hk hK hwk hz hzc
  have he : (fun x => (A x*adjointTest b z x-B x*adjointTest a z x)*k x) =
      fun x => ((x b*k x*A x)*z x-fderiv ℝ z x (e b)*k x*A x)-
        (k x*B x)*adjointTest a z x := by
    funext x
    dsimp [adjointTest]
    ring
  rw [he] at hh
  erw [integral_sub (hAxk.sub hflux) (hkB.integrable_mul (hadj a)),
    integral_sub hAxk hflux] at hh
  have heA : (fun x => z x*A x*K b x) = fun x => (A x*K b x)*z x := by funext x; ring
  have heB : (fun x => z x*B x*K a x) = fun x => (B x*K a x)*z x := by funext x; ring
  rw [heA,heB] at hh
  simp_rw [add_mul,sub_mul]
  erw [integral_add (hAxk.sub hAK) hBK,integral_sub hAxk hAK]
  simp only [Pi.mul_apply] at hh ⊢
  linarith

/-- A family of weighted curl identities yields a weak divergence equation.
The source is merely L1 and all fluxes are L2. -/
theorem divergence_of_weighted_curl
    {A : Fin m → E → ℝ} {B M : Fin m → Fin m → E → ℝ}
    {R : Fin m → Fin m → Fin m → E → ℝ}
    (hA : ∀ r, MemLp (A r) 2 γ) (hB : ∀ s r, MemLp (B s r) 2 γ)
    (hM : ∀ s r, MemLp (M s r) ⊤ γ) (hR : ∀ t s r, MemLp (R t s r) 2 γ)
    (hwM : ∀ s r, HasWeakGradient (M s r) (fun t => R t s r)) (j : Fin m)
    (hcurl : ∀ r s z, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, A r x*adjointTest s z x ∂γ) = ∫ x, B s r x*adjointTest j z x ∂γ)
    {p P W : E → ℝ} (hP : Integrable P γ)
    (hp : p =ᵐ[γ] (fun x => ∑ s, ∑ r, M s r x*B s r x))
    (hwP : ∀ z, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, P x*z x ∂γ) = ∫ x, p x*adjointTest j z x ∂γ)
    (hW : W =ᵐ[γ] (fun x => P x-∑ s, ∑ r,
      (x s*M s r x*A r x-A r x*R s s r x+B s r x*R j s r x)))
    {z : E → ℝ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    (∫ x, W x*z x ∂γ) =
      -(∑ s, ∑ r, ∫ x, fderiv ℝ z x (e s)*M s r x*A r x ∂γ) := by
  classical
  let S : Fin m → Fin m → E → ℝ := fun s r x =>
    x s*M s r x*A r x-A r x*R s s r x+B s r x*R j s r x
  have hzL : MemLp z ⊤ γ := hz.continuous.memLp_of_hasCompactSupport hzc
  have hAdj : MemLp (adjointTest j z) 2 γ :=
    (contDiff_adjointTest hz j).continuous.memLp_of_hasCompactSupport (hasCompactSupport_adjointTest hzc j)
  have hS (s r : Fin m) : Integrable (S s r) γ :=
    (((coordinate_mul_memLp (hM s r) s).integrable_mul (hA r)).sub
      ((hA r).integrable_mul (hR s s r))).add ((hB s r).integrable_mul (hR j s r))
  have hSz (s r : Fin m) : Integrable (fun x => S s r x*z x) γ :=
    (hS s r).mul_of_top_left hzL
  have hMB (s r : Fin m) : MemLp (fun x => M s r x*B s r x) 2 γ := (hM s r).mul (hB s r)
  have hMBz (s r : Fin m) : Integrable (fun x => (M s r x*B s r x)*adjointTest j z x) γ :=
    (hMB s r).integrable_mul hAdj
  have hsum (F : Fin m → Fin m → E → ℝ) (hF : ∀ s r, Integrable (F s r) γ) :
      (∫ x, ∑ s, ∑ r, F s r x ∂γ) = ∑ s, ∑ r, ∫ x, F s r x ∂γ := by
    rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun r _ => hF s r))]
    apply Finset.sum_congr rfl
    intro s _
    exact integral_finsetSum _ (fun r _ => hF s r)
  have hpz : (∫ x, P x*z x ∂γ) =
      ∑ s, ∑ r, ∫ x, (M s r x*B s r x)*adjointTest j z x ∂γ := by
    rw [hwP z hz hzc]
    calc
      _ = ∫ x, ∑ s, ∑ r, (M s r x*B s r x)*adjointTest j z x ∂γ := by
        apply integral_congr_ae
        filter_upwards [hp] with x hx
        simp only [hx,Finset.sum_mul]
      _ = _ := hsum _ hMBz
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ =>
      curl_product_identity (hA r) (hB s r) (hM s r) (fun t => hR t s r)
        (hwM s r) j s (hcurl r s) hz hzc
  simp only [Finset.sum_add_distrib] at hs
  rw [← hpz] at hs
  have hPz : Integrable (fun x => P x*z x) γ :=
    hP.mul_of_top_left hzL
  have hSzsum : Integrable (fun x => ∑ s, ∑ r, S s r x*z x) γ :=
    integrable_finsetSum _ (fun s _ => integrable_finsetSum _ (fun r _ => hSz s r))
  calc
    (∫ x, W x*z x ∂γ) = ∫ x, P x*z x-∑ s, ∑ r, S s r x*z x ∂γ := by
      apply integral_congr_ae
      filter_upwards [hW] with x hx
      simp only [hx,sub_mul,Finset.sum_mul,S]
    _ = (∫ x, P x*z x ∂γ)-(∑ s, ∑ r, ∫ x, S s r x*z x ∂γ) := by
      rw [integral_sub hPz hSzsum,hsum _ hSz]
    _ = _ := by
      change _ + _ = ∑ s, ∑ r, ∫ x, S s r x*z x ∂γ at hs
      linarith

end Submission.Obl.Root.GaussianH1Duality
