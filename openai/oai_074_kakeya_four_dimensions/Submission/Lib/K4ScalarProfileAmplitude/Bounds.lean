/- Adapted from: here:o266
Authors and original obligation source: session x0944, commit46cfb215.
Original ScalarAmplitude.lean; accepted o016 finite kernels retain their source headers. -/
import Submission.Lib.K4ScalarProfileAmplitude.Scalar.LiftCells
import Submission.Lib.K4ScalarProfileAmplitude.Scalar.Evaluation

/-! Scalar clustering with a separate Frostman amplitude. The accepted
`clustering_mass_bound` uses one constant for coefficient size, total
prior, incidence mass and Frostman bounds. Here the last constant is
independent. All finite binning, lifting and plank estimates are imported
from the accepted scalar-coefficient-clustering modules. -/

namespace Submission.Lib.K4ScalarProfileAmplitude.Bounds

open Set MeasureTheory
open Submission.Lib.K4ScalarProfileAmplitude.Scalar

noncomputable section

/-- The long-row estimate retains the actual Frostman amplitude `B`.
It never uses that amplitude to enlarge the coefficient envelope or
shorten the ordinary time rows. -/
theorem long_mass_bound {τ η C d p K R H Λ B δ : ℝ}
    (hinput : PlankEstimate τ η C) (hC : 0 < C) (hd : d < 1)
    (hp : 0 < p) (hK : 1 ≤ K) (hR : 3*K ≤ R)
    (hB : 0 < B) (hH : 0 ≤ H) (hΛ : 1 ≤ Λ) (_hδ : 0 ≤ δ)
    {D : ℕ} (hD : 1 ≤ D) (hlo : R ≤ (D:ℝ)*p) (hhi : (D:ℝ)*p ≤ 2*R)
    (hdense : (D:ℝ)^(1-η) ≤ (D:ℝ)*δ)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {a : X → Coeff} (ha : Measurable a) (E : Set (X×ℝ))
    (hunit : E ⊆ univ ×ˢ Icc (0:ℝ) 1)
    (hsize : ∀ l, ‖a l‖ ≤ K) (G : Set X) (hG : MeasurableSet G)
    (hrow : ∀ l ∈ G, ENNReal.ofReal δ ≤ volume {t : ℝ | (l,t) ∈ E})
    (F : Finset (ℤ×ℤ))
    (hsupport : ∀ l t, (l,t) ∈ E → (⌊t/p⌋,⌊quadratic (a l) t/p⌋) ∈ F)
    (hcap : ∀ b r, p ≤ r → ν {l | a l ∈ Metric.ball b r} ≤ ENNReal.ofReal (B*r^d))
    (hbin : ∀ q, ν {l | l ∈ G ∧ coefficientCode p (a l)=q} ≤ ENNReal.ofReal H) :
    δ*(ν G).toReal ≤ 500000000000*C*R^3/(D:ℝ)^2*(D:ℝ)^τ*
      (F.card:ℝ)*(B*(p*Λ)^(d-1)+Λ^3*H/p) := by
  classical
  have hD0 : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨n,rep,w,hrep,hinj,hwpos,hw,htotal⟩ :=
    exists_binned_prior ν ha hG hp (fun l _ => hsize l)
  let coeff : Fin n → Coeff := fun i => a (rep i)
  let marks : Fin n → Finset (Fin D) := fun i =>
    labeledTimeMarks D a G E p (coefficientCode p (coeff i))
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hwpos i).le
  have hwH : ∀ i, w i ≤ H := by
    intro i
    rw [hw i]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hbin (coefficientCode p (a (rep i))))
    simpa only [ENNReal.toReal_ofReal hH] using hh
  have hcluster : ∀ v : ℝ, p ≤ 2*v → ∀ S : Finset (Fin n),
      (∀ i ∈ S, ∀ j ∈ S, ‖coeff i-coeff j‖ ≤ 24*v) →
        ∑ i ∈ S, w i ≤ 32*B*v^d := by
    intro v hv S hS
    have hv0 : 0 < v := by linarith
    have hh := binned_ball_cap ν ha hG hp hB.le hv rep w hinj hw hcap S hS
    have h32 : (32:ℝ)^d ≤ 32 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 32) hd.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) hv0.le] at hh
    nlinarith [mul_le_mul_of_nonneg_right h32 (by positivity : 0 ≤ B*v^d)]
  let base : Fin n×Fin D → Plane := fun q =>
    normalizedBase R (coeff q.1) (((q.2:ℕ):ℝ)/(D:ℝ))
  let slope : Fin n×Fin D → Plane := fun q =>
    normalizedSlope R (coeff q.1) (((q.2:ℕ):ℝ)/(D:ℝ))
  let weight : Fin n×Fin D → ℝ := fun q => w q.1/(D:ℝ)
  let times : Fin n×Fin D → Finset (Fin D) := fun q => marks q.1
  let cap := 5000000*(R/(D:ℝ))^2*(B*(p*Λ)^(d-1)+Λ^3*H/p)
  have hcap0 : 0 < cap := by dsimp [cap]; positivity
  have hbounds : ∀ q, ‖base q‖ ≤ 1 ∧ ‖slope q‖ ≤ 1 := by
    intro q
    apply normalized_lift_bounds (hsize (rep q.1)) hK hR
    exact ⟨by positivity,(div_le_one hD0).mpr (by exact_mod_cast Nat.le_of_lt q.2.isLt)⟩
  have hmarks : ∀ i, (D:ℝ)*δ ≤ ((marks i).card:ℝ) := by
    intro i
    have hh := (hrow (rep i) (hrep i)).trans (volume_fiber_le_marks hD a G E p hunit (hrep i))
    have hr := (ENNReal.ofReal_le_ofReal_iff
      (by positivity : 0 ≤ ((marks i).card:ℝ)/(D:ℝ))).mp hh
    have hc := (le_div_iff₀ hD0).mp hr
    nlinarith
  have hplankcap : PlankCap D base slope weight cap := by
    apply lifted_plank_cap hD hR1 hp hB.le hH hΛ hd
    · apply (le_div_iff₀ hD0).mpr
      linarith
    · exact hw0
    · exact hwH
    · exact hinj
    · exact hcluster
  have hplank := plankEstimate_fintype hinput D hD base slope weight cap times hbounds
    (fun q => div_pos (hwpos q.1) hD0) hcap0 hplankcap (by
      intro q
      exact hdense.trans (hmarks q.1))
  have hcells : ((markedCells base slope times).card:ℝ) ≤
      100000*R*(D:ℝ)*(F.card:ℝ) := by
    apply marked_normalized_cells_bound hD hp hR1 hhi
      (fun q : Fin n×Fin D => coeff q.1)
      (fun q => (((q.2:ℕ):ℝ)/(D:ℝ))) times F hbounds
    intro q j hj
    exact marked_scalar_support hD hp hR1 hR hlo a G E F hunit
      (fun l _ => hsize l) hsupport (hrep q.1) hj
  have hsum : (∑ q, weight q*((times q).card:ℝ)) =
      ∑ i, w i*((marks i).card:ℝ) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [weight,times,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    field_simp
  have hlower : (D:ℝ)*δ*(ν G).toReal ≤ ∑ q, weight q*((times q).card:ℝ) := by
    rw [hsum,← htotal,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      nlinarith [mul_le_mul_of_nonneg_left (hmarks i) (hw0 i)])
  have hupper := hplank.trans (mul_le_mul_of_nonneg_left hcells
    (by positivity : 0 ≤ C*cap*(D:ℝ)^τ))
  apply (mul_le_mul_iff_right₀ hD0).mp
  calc
    (D:ℝ)*(δ*(ν G).toReal) = (D:ℝ)*δ*(ν G).toReal := by ring
    _ ≤ C*cap*(D:ℝ)^τ*(100000*R*(D:ℝ)*(F.card:ℝ)) := hlower.trans hupper
    _ = (D:ℝ)*(500000000000*C*R^3/(D:ℝ)^2*(D:ℝ)^τ*
        (F.card:ℝ)*(B*(p*Λ)^(d-1)+Λ^3*H/p)) := by
      dsimp only [cap]
      field_simp [hD0.ne']
      ring

/-- The quantitative scalar bound with independent Frostman amplitude.
The incidence and time constants involve `K`, while `B` appears only in
the two coefficient-scale estimates on the right. -/
theorem mass_bound {τ η C d p K R H Λ B : ℝ}
    (hinput : PlankEstimate τ η C) (hC : 0 < C) (hd : d < 1)
    (hp : 0 < p) (hK : 2 ≤ K) (hR : 3*K ≤ R)
    (hB : 0 < B) (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    {D : ℕ} (hD : 1 ≤ D) (hlo : R ≤ (D:ℝ)*p) (hhi : (D:ℝ)*p ≤ 2*R)
    (hdense : (D:ℝ)^(1-η) ≤ (D:ℝ)/K^3)
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {a : X → Coeff} (ha : Measurable a) (E : Set (X×ℝ)) (hE : MeasurableSet E)
    (hunit : E ⊆ univ ×ˢ Icc (0:ℝ) 1)
    (hsize : ∀ l, ‖a l‖ ≤ K) (hν : ν univ ≤ ENNReal.ofReal K)
    (hinc : ENNReal.ofReal (1/K) ≤ (ν.prod volume) E)
    (F : Finset (ℤ×ℤ))
    (hsupport : ∀ l t, (l,t) ∈ E → (⌊t/p⌋,⌊quadratic (a l) t/p⌋) ∈ F)
    (hcap : ∀ b r, p ≤ r → ν {l | a l ∈ Metric.ball b r} ≤ ENNReal.ofReal (B*r^d))
    (hbin : ∀ q, ν {l | coefficientCode p (a l)=q ∧
      ENNReal.ofReal (1/K^3) ≤ volume {t : ℝ | (l,t) ∈ E}} ≤ ENNReal.ofReal H) :
    1/(2*K^4) ≤ 500000000000*C*R^3/(D:ℝ)^2*(D:ℝ)^τ*
      (F.card:ℝ)*(B*(p*Λ)^(d-1)+Λ^3*H/p) := by
  have hK0 : 0 < K := by linarith
  let : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.ofReal_lt_top⟩
  let δ := 1/K^3
  let G := {l | ENNReal.ofReal δ ≤ volume {t : ℝ | (l,t) ∈ E}}
  have hG : MeasurableSet G :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left hE)
  have hshort : ENNReal.ofReal δ*ν univ ≤ ENNReal.ofReal (1/(2*K)) := by
    have hh : δ*K ≤ 1/(2*K) := by
      dsimp [δ]
      apply (le_div_iff₀ (by positivity : 0 < 2*K)).mpr
      field_simp
      nlinarith
    exact (mul_le_mul' le_rfl hν).trans (by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ δ)]
      exact ENNReal.ofReal_le_ofReal hh)
  have hlong : ENNReal.ofReal (1/(2*K)) ≤ ν G := by
    have hh := hinc.trans (incidence_mass_le_long_mass_add ν hE hunit (ENNReal.ofReal δ))
    have hh' : ENNReal.ofReal (1/(2*K))+ENNReal.ofReal (1/(2*K)) ≤
        ν G+ENNReal.ofReal (1/(2*K)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [show 1/(2*K)+1/(2*K)=1/K by ring]
      exact hh.trans (add_le_add le_rfl hshort)
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hh'
  have hr := ENNReal.toReal_mono (measure_ne_top ν G) hlong
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*K))] at hr
  have hbound := long_mass_bound hinput hC hd hp (by linarith) hR hB hH hΛ
    (by positivity : 0 ≤ δ) hD hlo hhi (by simpa only [δ,div_eq_mul_inv,one_mul] using hdense)
    ν ha E hunit hsize G hG (fun _ h => h) F hsupport hcap (by
      intro q
      simpa only [G,δ,mem_ofPred_eq,and_comm] using hbin q)
  apply le_trans _ hbound
  have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ δ)
  have hid : δ*(1/(2*K))=1/(2*K^4) := by dsimp only [δ]; field_simp
  rwa [hid] at hh

end

end Submission.Lib.K4ScalarProfileAmplitude.Bounds
