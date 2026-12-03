import Mathlib
import ChallengeDeps
import Submission.Obl.br3_selected_critical_information_profile
import Submission.Obl.br3_characteristic_plane_affine_decomposition
import Submission.Obl.br3_critical_aspect_plane_certificate.Assembly

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.br3_critical_aspect_plane_certificate

/-- The column-sum identity makes the physical-to-sorted index map surjective. -/
theorem reconstruction_surjective {n : ℕ} (r : Fin 4 → Fin n) (w : Fin 4 → ℝ)
    (hcol : ∀ k, (∑ j : Fin 4, if r j = k then w j else 0) = 1) (k : Fin n) :
    ∃ j, r j = k := by
  classical
  by_contra! h
  have hh := hcol k
  simp [h] at hh

end Submission.Obl.br3_critical_aspect_plane_certificate

open Submission.Obl.br3_critical_aspect_plane_certificate

/-!
The finite selected-profile child supplies the geometric data. The proved
analytic assembly on x0379 converts those data and o079 into the exact frozen
certificate. No analytic obligation is restated as a new child.
-/

theorem Submission.br3_critical_aspect_plane_certificate : (∀ d s α:ℝ,0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃ η ρ₁:ℝ,0 < η ∧ 0 < ρ₁ ∧ ∀ ρ:ℝ,0 < ρ → ρ < ρ₁ → ∀ (X:Finset (EuclideanSpace ℝ (Fin 2))) (μ:EuclideanSpace ℝ (Fin 2) → ℝ) (B:Finset ℕ) (ν a:ℕ → ℝ) (G:Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M:ℕ),(∀ x ∈ X,0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X,μ x = 1 → (∀ b ∈ B,0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B,ν b = 1 → (∀ (z:EuclideanSpace ℝ (Fin 2)) (r:ℝ),ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r),μ x ≤ ρ^(-η)*r^d) → (∀ t r:ℝ,ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r),ν b ≤ ρ^(-η)*r^s) → ρ^η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B),μ p.1*ν p.2 → (∀ b ∈ B,∃ S:Finset ℝ,S.card ≤ M ∧ ∀ x ∈ X,(x,b) ∈ G → ∃ c ∈ S,|x 1 - a b*x 0 - c| ≤ ρ) → ρ^(-(min 1 (min d ((d+s) / 2)))+α) ≤ (M:ℝ)) → ∀ γ:ℝ,0 < γ → γ < 1 → ∀ U:ℝ → ℝ → Prop,(∀ β E:ℝ,U β E ↔ ∀ κ:ℝ,0 < κ → ∃ ρ₀:ℝ,0 < ρ₀ ∧ ∀ ρ:ℝ,0 < ρ → ρ < min ρ₀ 1 → ∀ a:ℝ,0 ≤ a → a ≤ E → ∀ n m:ℕ,∀ (p:Fin n → Fin m → ℝ) (μ:Fin n → ℝ) (ν:Fin m → ℝ) (V A₀:Fin n → ℂ) (c:Fin m → ℝ) (r z w:Fin m → ℂ) (h:ℝ),(∀ i j,0 ≤ p i j) → (∑ i,∑ j,p i j) = 1 → (∀ i,μ i = ∑ j,p i j) → (∀ j,ν j = ∑ i,p i j) → (∀ i,‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j,c j ∈ Set.Icc (0:ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k,c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j,0 < p i j → |((V i - z j)*r j).re| ≤ 1 ∧ |((V i - z j)*r j).im| ≤ ρ^a ∧ |((A₀ i+c j • V i - w j)*r j).re| ≤ ρ ∧ |((A₀ i+c j • V i - w j)*r j).im| ≤ ρ^(a+1)) → (∀ B A:ℝ,∀ R Z W:ℂ,0 ≤ B → B ≤ A → A ≤ 1+a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z)*R).re| ≤ ρ^B ∧ |((V i - Z)*R).im| ≤ ρ^A ∧ |((A₀ i - W)*R).re| ≤ ρ^B ∧ |((A₀ i - W)*R).im| ≤ ρ^A),μ i ≤ ρ^((1+γ)*B+(1 - γ)*A - h)) → (1 - γ)*a - (∑ i,∑ j,p i j*(Real.log (p i j / (μ i*ν j))+2*Real.log ((∑ k,if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h+β+κ) → ∀ β:ℝ,γ < β → β ≤ 2 → (∀ E:ℝ,0 ≤ E → U β E) → ∀ m:ℝ,0 < m → (∀ δ:ℝ,0 < δ → ¬ U (β - δ) m) → (∀ E:ℝ,0 ≤ E → E < m → ∃ δ:ℝ,0 < δ ∧ U (β - δ) E) → ∀ (L:ℝ) (c:Fin 4 → ℝ) (W:Set (ℝ × ℝ)),L = 1+m → c = ![0,1,m,L] → W = {q|q.2 ∈ Set.Ioo (0:ℝ) 1} → ∃ (K:NNReal) (a:Fin 4 → (ℝ × ℝ) → ℝ) (D Φ:(ℝ × ℝ) → ℝ) (b S:ℝ → ℝ),LipschitzWith K Φ ∧ LipschitzWith K b ∧ LipschitzWith K S ∧ (∀ j,Measurable (a j)) ∧ Measurable D ∧ (∃ M:ℝ,∀ q,(∀ j,0 ≤ a j q ∧ a j q ≤ 1) ∧ 0 ≤ D q ∧ D q ≤ M) ∧ (∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∫ q,Φ q*(fderiv ℝ φ q) (1,0)) = -(∫ q,(∑ j,a j q)*φ q) ∧ (∫ q,Φ q*(fderiv ℝ φ q) (0,1)) = -(∫ q,((∑ j,c j*a j q)+D q)*φ q) ∧ ((∀ q,0 ≤ φ q) → (∫ q,a 3 q*(fderiv ℝ φ q) (-L,1)) ≤ (∫ q,D q*(fderiv ℝ φ q) (1,0)))) ∧ (∀ Q:Set (ℝ × ℝ),IsCompact Q → Q ⊆ W → ∃ M:ℝ,∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q,|φ q| ≤ 1) → (∀ j,|(∫ q,a j q*(fderiv ℝ φ q) (-c j,1))| ≤ M) ∧ |(∫ q,D q*(fderiv ℝ φ q) (1,0))| ≤ M) ∧ (∀ u ∈ Set.Ioo (0:ℝ) 1,0 ≤ b u ∧ b u+L*u ≤ L) ∧ (∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1),0 ≤ -deriv b u ∧ -deriv b u ≤ L ∧ 0 < deriv S u ∧ deriv S u ≤ 1) ∧ (∀ q ∈ W,0 ≤ q.1 → q.1+L*q.2 ≤ L → 2*q.1+(1-γ)*m*q.2+2*S q.2-β*q.2 ≤ Φ q) ∧ (∀ u ∈ Set.Ioo (0:ℝ) 1,Φ (b u,u) = 2*b u+(1-γ)*m*u+2*S u-β*u) ∧ (∀ᵐ q ∂MeasureTheory.volume.restrict W,0 < q.1 → q.1+L*q.2 < L → ∀ x z s B F:ℝ,x = a 0 q → z = a 3 q → s = deriv S q.2 → B = (∑ j,a j q)-2 → F = (∑ j,c j*a j q)-m → (0 < x → z < 1 → 1+s ≤ F-L/2*B) ∧ (0 < x → 1+s ≤ F+L*(1-z)) ∧ (z < 1 → 1+s ≤ F-L*B+L*x) ∧ (0 < x → z < 1 → ∀ v:ℝ,0 ≤ v → v ≤ L/2 → 1+s ≤ F-v*B+(L-v)*(1-z))) ∧ (∀ l:ℝ,0 < l → l < min 1 m → ∀ u ∈ Set.Ioo (0:ℝ) 1,∃ e:ℝ,0 < e ∧ e < u ∧ ∀ᵐ h ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) e),γ*l*h ≤ ∫ i in Set.Icc (b u) (b u+l*h),a 0 (i,u-h)) := by
  classical
  intro Hproj γ hγ hγ1 U hU β hβ hβ2 Hbase m hm Hcritical Hbelow L c W hL hc hW
  obtain ⟨n, v, E, d, r, w, Kf, f, b, S, τ, C, Dm, P,
    hn, hv, hE, hd, hw, hcol, hw0, hw3, hC, hDm, hP,
    hf, hb, hS, hinc, hmix, hbreg, hder, hobs, hcontact, hclose, hxgain⟩ :=
    Submission.br3_selected_critical_information_profile Hproj γ hγ hγ1 U hU
      β hβ hβ2 Hbase m hm Hcritical Hbelow L c W hL hc hW
  clear Hproj hU Hbase Hcritical Hbelow U hγ hγ1 hβ hβ2
  subst L
  subst c
  subst W
  have hvbound : ∀ k, 0 ≤ v k ∧ v k ≤ 1+m := by
    intro k
    obtain ⟨j, rfl⟩ := reconstruction_surjective r w hcol k
    rw [(hw j).2.2]
    fin_cases j <;> constructor <;> norm_num <;> linarith
  have hv0 : v (r 0) = 0 := by simpa using (hw 0).2.2
  have hv3 : v (r 3) = 1+m := by simpa using (hw 3).2.2
  have hnpos : 0 < n := by omega
  have hfirst : (r 0).val = 0 := by
    by_contra hne
    have hpos : 0 < (r 0).val := Nat.pos_of_ne_zero hne
    have hlt := hv (show (⟨0, hnpos⟩ : Fin n) < r 0 from hpos)
    rw [hv0] at hlt
    exact (not_lt_of_ge (hvbound ⟨0, hnpos⟩).1) hlt
  have hlast : (r 3).val = n-1 := by
    have hle : (r 3).val ≤ n-1 := by have := (r 3).isLt; omega
    apply le_antisymm hle
    by_contra hnot
    have hlt : (r 3).val < n-1 := by omega
    have htop : n-1 < n := by omega
    have hvl := hv (show r 3 < (⟨n-1, htop⟩ : Fin n) from hlt)
    rw [hv3] at hvl
    exact (not_lt_of_ge (hvbound ⟨n-1, htop⟩).2) hvl
  let σ : ClockSetting m :=
    { n := n
      two_le := hn
      c := v
      mono := hv
      E := E
      E_lt := hE
      d := d
      d_nonneg := hd
      ι := r
      ω := w
      clock := fun j => (hw j).2.2
      weight_sum := fun k => by simpa only [Finset.sum_filter] using hcol k
      weight_nonneg := fun j => (hw j).1
      weight_cap := fun j => (hw j).2.1
      first := hfirst
      first_weight := hw0
      last := hlast
      last_weight := hw3 }
  have hCσ : C = σ.cone := hC
  have hDmσ : Dm = σ.domain := by
    dsimp only [ClockSetting.domain]
    rw [← hCσ]
    exact hDm
  have hPσ : P = σ.plane := hP
  have hrates : ∀ᵐ q ∂MeasureTheory.volume.restrict strip,
      0 < q.1 → q.1+(1+m)*q.2 < 1+m →
      ∀ (A : Fin σ.n → ℝ) (D : ℝ), IsBlowup σ f (σ.plane q) A D →
        ClosureIneqs m (deriv S q.2) (σ.certRate A) := by
    filter_upwards [hclose] with q hq
    intro hq0 hqL A D hbu x z B F hx hz hB hF
    obtain ⟨h, hhpos, hhlim, hbl⟩ := hbu
    have hbl' : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ l in Filter.atTop,
        ∀ ξ ∈ C, ‖ξ‖ ≤ R →
          |(f (P q+h l • ξ)-f (P q))/h l-
            ((∑ j, A j*ξ j.castSucc)+D*ξ (Fin.last n))| ≤ ε := by
      simpa only [hCσ, hPσ] using hbl
    have hx' : x = A (r 0) := by
      change x = w 0 * A (r 0) at hx
      simpa only [hw0, one_mul] using hx
    have hz' : z = A (r 3) := by
      change z = w 3 * A (r 3) at hz
      simpa only [hw3, one_mul] using hz
    have hB' : B = (∑ j, A j)-2 :=
      hB.trans (congrArg (fun t : ℝ => t-2) (σ.sum_certRate A))
    have hF' : F = (∑ j, v j*A j)-m :=
      hF.trans (congrArg (fun t : ℝ => t-m) (σ.sum_clock_certRate A))
    exact hq hq0 hqL h A D x z (deriv S q.2) B F hhpos hhlim hbl' hx' hz' rfl hB' hF'
  let data : PlaneData γ β m σ :=
    { K := Kf
      f := f
      lip := hf
      inc := by simpa only [hDmσ] using hinc
      mix := by simpa only [hDmσ] using hmix
      Kp := Kf
      b := b
      S := S
      lip_b := hb
      lip_S := hS
      τ := -τ
      b_range := hbreg
      deriv_ae := hder
      obstacle := by simpa only [hPσ, sub_neg_eq_add, strip] using hobs
      contact := by simpa only [hPσ, sub_neg_eq_add] using hcontact
      xgain := by simpa only [hPσ] using hxgain
      rates := hrates }
  change ∃ (K : NNReal) (a : Fin 4 → (ℝ × ℝ) → ℝ)
      (D Φ : (ℝ × ℝ) → ℝ) (b S : ℝ → ℝ),
    Certificate γ β m (1+m) (certClock m) strip K a D Φ b S
  exact certificate_of_planeData hm Submission.br3_characteristic_plane_affine_decomposition σ data
