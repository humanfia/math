import Mathlib
import ChallengeDeps
import Submission.Obl.br3_selected_profile_affine_block_laws
import Submission.Obl.br3_affine_block_law_closure_rules
set_option linter.unusedVariables false

/-!
# `Submission.br3_selected_critical_information_profile`

Glue of split of o134 (session x0835). The two children are

* `Submission.br3_selected_profile_affine_block_laws` (no projection hypothesis):
  the selected sorted/grouped profile with every frozen conjunct of o134 except the
  closure rules, and, at almost every strict aperture point and for every inward
  affine tuple, rate bounds and finite one-label affine block-law families;
* `Submission.br3_affine_block_law_closure_rules` (with the projection hypothesis):
  such block-law families give the four frozen closure rules.

The glue copies every conjunct of the first child, lifts the almost-everywhere
time-derivative bounds from the time axis to the strip, reads the surjectivity of
the clock map off the column sums, and applies the second child at every affine
tuple.
-/

namespace Submission.Obl.br3_selected_critical_information_profile

open MeasureTheory

/-- An almost-everywhere statement on the time interval `(0,1)` holds almost
everywhere on the strip `{q | q.2 ∈ (0,1)}`, read at the time coordinate. -/
theorem ae_strip_of_ae_time {p : ℝ → Prop}
    (h : ∀ᵐ u ∂volume.restrict (Set.Ioo (0:ℝ) 1), p u) :
    ∀ᵐ q ∂volume.restrict {q : ℝ × ℝ | q.2 ∈ Set.Ioo (0:ℝ) 1}, p q.2 := by
  have h1 : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.Ioo (0:ℝ) 1 → p u :=
    (ae_restrict_iff' measurableSet_Ioo).1 h
  have h2 : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q.2 ∈ Set.Ioo (0:ℝ) 1 → p q.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae h1
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Ioo (0:ℝ) 1} :=
    measurable_snd measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hmeas] with q hq hqW
  exact hq hqW

/-- Column sums equal to one force every sorted index to be hit by the clock map. -/
theorem surjective_of_column_sums {n : ℕ} (r : Fin 4 → Fin n) (w : Fin 4 → ℝ)
    (hcol : ∀ k, (∑ j : Fin 4, if r j = k then w j else 0) = 1) :
    ∀ i, ∃ j, r j = i := by
  intro i
  by_contra hne
  push Not at hne
  have h0 : (∑ j : Fin 4, if r j = i then w j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hne j]
  have := hcol i
  rw [h0] at this
  exact zero_ne_one this

end Submission.Obl.br3_selected_critical_information_profile

theorem Submission.br3_selected_critical_information_profile : (∀d s α:ℝ,0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃η ρ₁:ℝ,0 < η ∧ 0 < ρ₁ ∧ ∀ρ:ℝ,0 < ρ → ρ < ρ₁ → ∀(X:Finset (EuclideanSpace ℝ (Fin 2))) (μ:EuclideanSpace ℝ (Fin 2) → ℝ) (B:Finset ℕ) (ν a:ℕ → ℝ) (G:Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M:ℕ),(∀x ∈ X,0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X,μ x = 1 → (∀b ∈ B,0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B,ν b = 1 → (∀(z:EuclideanSpace ℝ (Fin 2)) (r:ℝ),ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r),μ x ≤ ρ^(-η)*r^d) → (∀t r:ℝ,ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r),ν b ≤ ρ^(-η)*r^s) → ρ^η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B),μ p.1*ν p.2 → (∀b ∈ B,∃S:Finset ℝ,S.card ≤ M ∧ ∀x ∈ X,(x,b) ∈ G → ∃c ∈ S,|x 1 - a b*x 0 - c| ≤ ρ) → ρ^(-(min 1 (min d ((d+s) / 2)))+α) ≤ (M:ℝ)) → ∀γ:ℝ,0 < γ → γ < 1 → ∀U:ℝ → ℝ → Prop,(∀β E:ℝ,U β E ↔ ∀κ:ℝ,0 < κ → ∃ρ₀:ℝ,0 < ρ₀ ∧ ∀ρ:ℝ,0 < ρ → ρ < min ρ₀ 1 → ∀a:ℝ,0 ≤ a → a ≤ E → ∀n m:ℕ,∀(p:Fin n → Fin m → ℝ) (μ:Fin n → ℝ) (ν:Fin m → ℝ) (V A₀:Fin n → ℂ) (c:Fin m → ℝ) (r z w:Fin m → ℂ) (h:ℝ),(∀i j,0 ≤ p i j) → (∑ i,∑ j,p i j) = 1 → (∀i,μ i = ∑ j,p i j) → (∀j,ν j = ∑ i,p i j) → (∀i,‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀j,c j ∈ Set.Icc (0:ℝ) 1 ∧ ‖r j‖ = 1) → (∀j k,c j ≠ c k → ρ ≤ |c j - c k|) → (∀i j,0 < p i j → |((V i - z j)*r j).re| ≤ 1 ∧ |((V i - z j)*r j).im| ≤ ρ^a ∧ |((A₀ i+c j • V i - w j)*r j).re| ≤ ρ ∧ |((A₀ i+c j • V i - w j)*r j).im| ≤ ρ^(a+1)) → (∀B A:ℝ,∀R Z W:ℂ,0 ≤ B → B ≤ A → A ≤ 1+a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z)*R).re| ≤ ρ^B ∧ |((V i - Z)*R).im| ≤ ρ^A ∧ |((A₀ i - W)*R).re| ≤ ρ^B ∧ |((A₀ i - W)*R).im| ≤ ρ^A),μ i ≤ ρ^((1+γ)*B+(1 - γ)*A - h)) → (1 - γ)*a - (∑ i,∑ j,p i j*(Real.log (p i j / (μ i*ν j))+2*Real.log ((∑ k,if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h+β+κ) → ∀β:ℝ,γ < β → β ≤ 2 → (∀E:ℝ,0 ≤ E → U β E) → ∀m:ℝ,0 < m → (∀δ:ℝ,0 < δ → ¬ U (β - δ) m) → (∀E:ℝ,0 ≤ E → E < m → ∃δ:ℝ,0 < δ ∧ U (β - δ) E) → ∀(L:ℝ) (c:Fin 4 → ℝ) (W:Set (ℝ × ℝ)),L = 1+m → c = ![0,1,m,L] → W = {q|q.2 ∈ Set.Ioo 0 1} → ∃(n:ℕ) (v:Fin n → ℝ) (E:Finset (Fin n × Fin n)) (d:Fin (n+1) → ℝ) (r:Fin 4 → Fin n) (w:Fin 4 → ℝ) (K:NNReal) (f:(Fin (n+1) → ℝ) → ℝ) (b S:ℝ → ℝ) (τ:ℝ) (C Dm:Set (Fin (n+1) → ℝ)) (P:(ℝ × ℝ) → Fin (n+1) → ℝ), 2 ≤ n ∧ StrictMono v ∧ (∀e∈E,e.1 < e.2) ∧ (∀j,0 ≤ d j) ∧ (∀j,0 ≤ w j ∧ w j*d (r j).castSucc ≤ 1 ∧ v (r j)=c j) ∧ (∀k,(∑ j:Fin 4,if r j=k then w j else 0)=1) ∧ w 0=1 ∧ w 3=1 ∧ C={z|∀j k:Fin n,(j,k)∈E → z k.castSucc-z j.castSucc ≤ (v k-v j)*z (Fin.last n)} ∧ Dm={z|z∈C ∧ z (Fin.last n)∈Set.Ioo (0:ℝ) 1} ∧ P=(fun q=>Fin.snoc (fun j=>q.1+v j*q.2) q.2) ∧ LipschitzWith K f ∧ LipschitzWith K b ∧ LipschitzWith K S ∧ (∀z j t,z∈Dm → 0 ≤ t → z+t • Pi.single j 1∈Dm → 0 ≤ f (z+t • Pi.single j 1)-f z ∧ f (z+t • Pi.single j 1)-f z ≤ d j*t) ∧ (∀z j k (t s:ℝ),j ≠ k → 0 ≤ t → 0 ≤ s → z∈Dm → z+t • Pi.single j 1∈Dm → z+s • Pi.single k 1∈Dm → z+t • Pi.single j 1+s • Pi.single k 1∈Dm → f (z+t • Pi.single j 1+s • Pi.single k 1)-f (z+t • Pi.single j 1)-f (z+s • Pi.single k 1)+f z ≤ 0) ∧ (∀u∈Set.Ioo (0:ℝ) 1,0 ≤ b u ∧ b u+L*u ≤ L) ∧ (∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1),0 ≤ -deriv b u ∧ -deriv b u ≤ L ∧ 0 < deriv S u ∧ deriv S u ≤ 1) ∧ (∀q∈W,0 ≤ q.1 → q.1+L*q.2 ≤ L → 2*q.1+(1-γ)*m*q.2+2*S q.2-β*q.2 ≤ f (P q)+τ) ∧ (∀u∈Set.Ioo (0:ℝ) 1,f (P (b u,u))+τ=2*b u+(1-γ)*m*u+2*S u-β*u) ∧ (∀ᵐ q ∂MeasureTheory.volume.restrict W,0 < q.1 → q.1+L*q.2 < L → ∀(h:ℕ → ℝ) (A:Fin n → ℝ) (D x z s B F:ℝ),(∀l,0 < h l) → Filter.Tendsto h Filter.atTop (nhds (0:ℝ)) → (∀R ε:ℝ,0 < R → 0 < ε → ∀ᶠ l in Filter.atTop,∀ξ∈C,‖ξ‖ ≤ R → |(f (P q+h l • ξ)-f (P q))/h l-((∑ j,A j*ξ j.castSucc)+D*ξ (Fin.last n))| ≤ ε) → x=A (r 0) → z=A (r 3) → s=deriv S q.2 → B=(∑ j,A j)-2 → F=(∑ j,v j*A j)-m → (0 < x → z < 1 → 1+s ≤ F-L/2*B) ∧ (0 < x → 1+s ≤ F+L*(1-z)) ∧ (z < 1 → 1+s ≤ F-L*B+L*x) ∧ (0 < x → z < 1 → ∀t:ℝ,0 ≤ t → t ≤ L/2 → 1+s ≤ F-t*B+(L-t)*(1-z))) ∧ (∀u∈Set.Ioo (0:ℝ) 1,∃μ:ℝ,0 < μ ∧ ∀t:ℝ,0 ≤ t → t ≤ μ → γ*t ≤ f (P (b u,u)+t • Pi.single (r 0).castSucc 1)-f (P (b u,u))) := by
  intro hPROJ γ hγ hγ1 U hU β hγβ hβ2 hUβ m hm hcrit hbelow L c W hL hc hW
  obtain ⟨n, v, E, d, r, w, K, f, b, S, τ, C, Dm, P, hn, hv, hE, hd, hw, hcol, hw0, hw3, hC,
    hDm, hP, hf, hb, hS, hcap, hmix, hrange, hderiv, hobs, hcontact, hblocks, hgain⟩ :=
    Submission.br3_selected_profile_affine_block_laws γ hγ hγ1 U hU β hγβ hβ2 hUβ m hm hcrit
      hbelow L c W hL hc hW
  obtain ⟨σ, hσ, hσ1, hae⟩ := hblocks
  refine ⟨n, v, E, d, r, w, K, f, b, S, τ, C, Dm, P, hn, hv, hE, hd, hw, hcol, hw0, hw3, hC,
    hDm, hP, hf, hb, hS, hcap, hmix, hrange, hderiv, hobs, hcontact, ?_, hgain⟩
  have hclock : ∀ j, v (r j) = ![0, 1, m, 1 + m] j := by
    intro j
    rw [(hw j).2.2, hc, hL]
  have hsurj :=
    Submission.Obl.br3_selected_critical_information_profile.surjective_of_column_sums r w hcol
  have hs : ∀ᵐ q ∂MeasureTheory.volume.restrict W, 0 < deriv S q.2 ∧ deriv S q.2 ≤ 1 := by
    subst hW
    exact Submission.Obl.br3_selected_critical_information_profile.ae_strip_of_ae_time (p := fun u => 0 < deriv S u ∧ deriv S u ≤ 1)
      (hderiv.mono fun u hu => ⟨hu.2.2.1, hu.2.2.2⟩)
  filter_upwards [hae, hs] with q hq hsq
  intro hq1 hq2 h A D x z s B F hpos htend hconv hx hz hsdef hB hF
  obtain ⟨hrates, hfam⟩ := hq hq1 hq2 h A D hpos htend hconv
  subst hsdef
  exact Submission.br3_affine_block_law_closure_rules hPROJ m n v r A (deriv S q.2) σ hm hv
    hclock hsurj hrates hsq.1 hsq.2 hσ hσ1 hfam L x z B F hL hx hz hB hF
