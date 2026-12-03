import Submission.Lib.StationaryArcKernels
import Submission.Lib.SublinearAnchors
import Submission.Lib.WideBandCells
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Empirical

namespace Submission.Obl.E197__exists_sublinear_anchor_in_kernel_coset

open Function Filter Set MeasureTheory
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry Submission.Lib.StationaryArcKernels
open Submission.Lib.WideBandCells
open scoped Topology

/-- On a positive-angle subsequence the reciprocal angle tends to infinity and
stays below the model scale by a factor tending to zero. -/
theorem exists_positive_phase_scale {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {γ : Coeff} (hγ : ∃ p ∈ m.group, characterValue γ p ≠ 0)
    (hshift : characterValue γ m.shift = 0) (hs : PositiveSamples m γ) :
    ∃ (j : ℕ → ℕ) (β : ℕ → ℝ), Tendsto j atTop atTop ∧ (∀ n, 0 < β n) ∧
      (∀ n, characterValue γ (m.frequency (j n)) = (β n : Torus)) ∧
      Tendsto β atTop (𝓝 0) ∧ Tendsto (fun n ↦ m.scale (j n)*β n) atTop atTop := by
  obtain ⟨j,hj,hang⟩ := exists_seq_forall_of_frequently hs
  choose β hb hβ using hang
  have hnorm (n : ℕ) : ‖characterValue γ (m.frequency (j n))‖ = β n := by
    rw [← hβ n, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by
      rw [abs_of_pos (hb n).1, abs_one]; exact (hb n).2), abs_of_pos (hb n).1]
  have hc := ((continuous_evalChar γ).continuousAt.tendsto.comp
    (hm.2.2.2.2.2.2.2.1.comp hj)).norm
  change Tendsto (fun n ↦ ‖characterValue γ (m.frequency (j n))‖) _ (𝓝 ‖characterValue γ m.shift‖) at hc
  have hrate := ((hm.2.2.2.2.2.2.2.2.2.1 γ).2 hγ).comp hj
  change Tendsto (fun n ↦ m.scale (j n)*‖characterValue γ (m.frequency (j n))‖) _ _ at hrate
  exact ⟨j,β,hj,fun n ↦ (hb n).1,fun n ↦ (hβ n).symm,by simpa [hnorm, hshift] using hc,
    by simpa only [comp_apply,hnorm] using hrate⟩

private theorem colour_entry_of_pos {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    (c : Bool) (a : ℤ) (ha : 0 < a) (hc : colour e a = c) : ∃ i, (e c i : ℤ) = a := by
  classical
  have ha' : a.toNat ∈ range (e false) ∪ range (e true) := he.1.2.2.symm ▸
    (show a.toNat ∈ Ioi 0 by change 0 < a.toNat; omega)
  have hr : a.toNat ∈ range (e c) := by
    cases c <;> simp [colour] at hc
    · exact ha'.resolve_right (by simpa using hc)
    · exact hc
  obtain ⟨i,hi⟩ := hr
  exact ⟨i,by rw [hi,Int.toNat_of_nonneg ha.le]⟩

private theorem pos_fraction_meets {lo hi : ℤ} {S : Set ℤ} (h : 0 < fraction lo hi S) :
    ∃ i ∈ Finset.Ico lo hi, i ∈ S := by
  classical
  by_contra! hn
  have hempty : ((Finset.Ico lo hi).filter (· ∈ S)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr hn
  exact h.ne' (by simp [fraction,intervalCount,hempty])

/-- A fixed arithmetic progression contains a colour entry when the reciprocal
angle is large, with angle in a common compact subinterval of the requested band. -/
theorem entries_in_angle_annulus {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {d : ℝ} (hd : 0 < d) (hprop : LowerProportions e 1 3 d) (c : Bool)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 0)) (hpos : ∀ n, 0 < β n)
    (a : ℝ) (ha : 0 < a) (M : ℕ) (hM : 0 < M) (v : ℤ) :
    ∀ᶠ n in atTop, ∃ i : ℕ, (∃ k : ℤ, (e c i : ℤ) = M*k+v) ∧
      (e c i : ℝ)*β n ∈ Icc (a/2) (4*a) := by
  let T (n : ℕ) := (a/(M:ℝ))*(β n)⁻¹
  have hT : Tendsto T atTop atTop := Tendsto.const_mul_atTop (div_pos ha (by exact_mod_cast hM))
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hβ,.of_forall hpos⟩))
  have hv : Tendsto (fun n ↦ (v : ℝ)*β n) atTop (𝓝 0) := by simpa using hβ.const_mul (v:ℝ)
  filter_upwards [hT.eventually (hprop M hM v c),hv.eventually (Ioo_mem_nhds
    (show -(a/2) < 0 by linarith) (show 0 < a/2 by linarith))] with n hcount hn
  obtain ⟨k,hk,hcol⟩ := pos_fraction_meets (hd.trans_le hcount)
  let z := (M : ℤ)*k+v
  have hdiv : T n * ((M : ℝ)*β n) = a := by dsimp only [T]; field_simp [(hpos n).ne']
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hk
  have h₁ : T n ≤ (k:ℝ) := by simpa [cut] using Int.ceil_le.mp hl
  have h₂ : (k:ℝ) < 3*T n := Int.lt_ceil.mp hr
  have hfac : 0 < (M : ℝ)*β n := mul_pos (by exact_mod_cast hM) (hpos n)
  have hzb : (z : ℝ)*β n ∈ Icc (a/2) (4*a) := by
    change (((M : ℤ)*k+v:ℤ):ℝ)*β n ∈ _
    push_cast
    have h1 := mul_le_mul_of_nonneg_right h₁ hfac.le
    have h2 := mul_lt_mul_of_pos_right h₂ hfac
    rw [hdiv] at h1
    rw [mul_assoc,hdiv] at h2
    constructor <;> nlinarith only [h1,h2,hn.1,hn.2,ha]
  have hz : 0 < z := by
    have hz' := (mul_pos_iff_of_pos_right (hpos n)).mp ((by linarith : 0 < a/2).trans_le hzb.1)
    exact_mod_cast hz'
  obtain ⟨i,hi⟩ := colour_entry_of_pos he c z hz hcol
  exact ⟨i,⟨k,hi⟩, (show (e c i : ℝ) = (z : ℝ) by exact_mod_cast hi).symm ▸ hzb⟩

open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open scoped BoundedContinuousFunction

/-- The total empirical weight converges to one, and bounds every prefix rank. -/
theorem eventually_bounded_sample_ranks {m : Model} {e : Bool → ℕ → ℕ}
    (hm : m.Realizes e) (he : AvoidingPartition e) :
    ∀ᶠ j in atTop, ∀ c i, rankAt (e c) (m.scale j) i ∈ Icc (0:ℝ) 2 := by
  obtain ⟨hscale,_,_,_,_,_,_,_,_,_,_,_,hweak⟩ := hm
  let w (j : ℕ) (x : Bool × ℕ) := enumerationWeight (m.scale j) (e x.1 x.2)
  have htotal : Tendsto (fun j ↦ ∑' x, w j x) atTop (𝓝 1) := by
    have hw := hweak (1 : Entry →ᵇ ℝ)
    simpa [w,enumerationWeight,neg_div,tsum_div_const] using hw
  filter_upwards [htotal.eventually_lt_const (by norm_num : (1:ℝ)<2)] with j hj c i
  let bin : ℕ ↪ Bool × ℕ := ⟨fun k ↦ (c,k),fun _ _ h ↦ congrArg Prod.snd h⟩
  have hpos (z : Bool × ℕ) : 0 ≤ w j z := div_nonneg (Real.exp_pos _).le (hscale j).le
  have hsub := (summable_partitionWeight he.1 (hscale j)).sum_le_tsum ((Finset.range i).map bin)
    (fun z _ ↦ hpos z)
  rw [Finset.sum_map] at hsub
  have heq : rankAt (e c) (m.scale j) i = ∑ k ∈ Finset.range i, w j (bin k) :=
    Finset.sum_div _ _ _
  rw [heq]
  exact ⟨Finset.sum_nonneg (fun k _ ↦ hpos _), hsub.trans hj.le⟩

/-- Data of a small anchor along one subsequence. The chosen integers follow the
given shift-orbit point modulo every fixed integer. -/
structure DriftingAnchor (m : Model) (γ : Coeff) (h : Phase)
    (τ : ℝ) (α : Phase) where
  sample : ℕ → ℕ
  value : ℕ → ℕ
  angle : ℕ → ℝ
  reference : ℕ → ℤ
  sample_tendsto : Tendsto sample atTop atTop
  angle_eq : ∀ n, characterValue γ (m.frequency (sample n)) = (angle n : Torus)
  angle_tendsto : Tendsto angle atTop (𝓝 0)
  angle_scaled : Tendsto (fun n ↦ (value n : ℝ)*angle n) atTop (𝓝 τ)
  sublinear : Tendsto (fun n ↦ (value n : ℝ)/m.scale (sample n)) atTop (𝓝 0)
  phase_tendsto : Tendsto (fun n ↦ value n • m.frequency (sample n)) atTop (𝓝 α)
  reference_tendsto : Tendsto (fun n ↦ reference n • m.shift) atTop (𝓝 h)
  congruences : ∀ b : ℕ, 0 < b → ∀ᶠ n in atTop, (b : ℤ) ∣ (value n : ℤ)-reference n

/-- Lower proportions on the arithmetic progressions yield an attainable phase at
a small positive angle, with all fixed congruences of the orbit approximants. -/
theorem exists_drifting_anchor {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (he : AvoidingPartition e) {d : ℝ} (hd : 0 < d) (hprop : LowerProportions e 1 3 d)
    {γ : Coeff} (hγ : ∃ p ∈ m.group, characterValue γ p ≠ 0)
    (hshift : characterValue γ m.shift = 0) (hs : PositiveSamples m γ) (c : Bool)
    {h : Phase} (hh : h ∈ shiftOrbit m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (τ ρ : ℝ) (α : Phase), τ ∈ Ioo (0 : ℝ) δ ∧
      Submission.Lib.SublinearAnchors.Attainable e m c α ρ ∧ Nonempty (DriftingAnchor m γ h τ α) := by
  obtain ⟨s,β,hs',hβ,hχ,hzero,hlarge⟩ := exists_positive_phase_scale hm hγ hshift hs
  obtain ⟨v',hv',hv⟩ := mem_closure_iff_seq_limit.mp hh
  choose v hveq using hv'
  have hvlim : Tendsto (fun n ↦ v n • m.shift) atTop (𝓝 h) := hv.congr fun n ↦ (hveq n).symm
  let a := δ/8
  have ha : 0 < a := by dsimp [a]; positivity
  have pick (n : ℕ) : ∃ j ≥ n, ∃ i : ℕ,
      (∃ k : ℤ, (e c i : ℤ) = n.factorial*k+v n) ∧
      (e c i : ℝ)*β j ∈ Icc (a/2) (4*a) ∧ rankAt (e c) (m.scale (s j)) i ∈ Icc (0:ℝ) 2 := by
    have h := entries_in_angle_annulus he hd hprop c hzero hβ a ha _ n.factorial_pos (v n)
    obtain ⟨j,hj,⟨i,hi,hscale⟩,hb⟩ := ((eventually_ge_atTop n).and
      (h.and (hs'.eventually (eventually_bounded_sample_ranks hm he)))).exists
    exact ⟨j,hj,i,hi,hscale,hb c i⟩
  choose j hj i hcon hθ hr using pick
  choose k hk using hcon
  let b (n : ℕ) := e c (i n)
  let θ (n : ℕ) := (b n : ℝ)*β (j n)
  let y (n : ℕ) : ℝ × ℝ × Phase :=
    (θ n,rankAt (e c) (m.scale (s (j n))) (i n),b n • m.frequency (s (j n)))
  let A : Set (ℝ × ℝ × Phase) := Icc (a/2) (4*a) ×ˢ (Icc (0:ℝ) 2 ×ˢ univ)
  have hc : IsCompact A := isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  obtain ⟨⟨τ,ρ,α⟩,hmem,φ,hφ,hlim⟩ := hc.tendsto_subseq (x := y) (fun n ↦ ⟨hθ n,hr n,mem_univ _⟩)
  have hjlim := tendsto_atTop_mono hj tendsto_id
  let l (n : ℕ) := s (j (φ n))
  have hl : Tendsto l atTop atTop := hs'.comp (hjlim.comp hφ.tendsto_atTop)
  have hangle : Tendsto (fun n ↦ θ (φ n)) atTop (𝓝 τ) := (continuous_fst.tendsto _).comp hlim
  have hcsize : Tendsto (fun n ↦ (b (φ n) : ℝ)/m.scale (l n)) atTop (𝓝 0) := by
    apply (hangle.div_atTop (hlarge.comp (hjlim.comp hφ.tendsto_atTop))).congr
    intro n
    change ((b (φ n):ℝ)*β (j (φ n)))/(m.scale (l n)*β (j (φ n))) = _
    field_simp [(hβ (j (φ n))).ne']
  have hphase : Tendsto (fun n ↦ b (φ n) • m.frequency (l n)) atTop (𝓝 α) := ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hrank : Tendsto (fun n ↦ rankAt (e c) (m.scale (l n)) (i (φ n))) atTop (𝓝 ρ) := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hτ : τ ∈ Icc (a/2) (4*a) := hmem.1
  refine ⟨τ,ρ,α,⟨by linarith [hτ.1],by dsimp [a] at hτ; linarith [hτ.2]⟩,?_,?_⟩
  · intro J
    apply mem_closure_of_tendsto ((hcsize.prodMk_nhds hphase).prodMk_nhds hrank)
    filter_upwards [hl.eventually (eventually_ge_atTop J)] with n hn
    exact ⟨l n,hn,i (φ n),rfl⟩
  · refine ⟨⟨l,fun n ↦ b (φ n),fun n ↦ β (j (φ n)),v ∘ φ,hl,fun n ↦ hχ _,
      hzero.comp (hjlim.comp hφ.tendsto_atTop),hangle,hcsize,hphase,hvlim.comp hφ.tendsto_atTop,?_⟩⟩
    intro M hM
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop M)] with n hn
    have hdvd : (M : ℤ) ∣ ((φ n).factorial : ℤ) := by exact_mod_cast Nat.dvd_factorial hM hn
    dsimp only [comp_apply,b]
    rw [hk,add_sub_cancel_right]
    exact hdvd.mul_right _

end Submission.Obl.E197__exists_sublinear_anchor_in_kernel_coset
