-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/BoxBessel.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.Analytic
import Submission.Obl.br3_packet_preliminary_rate.SmoothMoving
import Submission.Obl.br3_packet_preliminary_rate.TimeScales

namespace Submission.Obl.br3_packet_preliminary_rate

open MeasureTheory Finset
open scoped ContDiff

/-- The physical nearby-time estimate supplies the exact Bessel input of
the packet growth framework. -/
theorem boxBessel_of_valid (B : ClassBounds) (hB : B.Valid) : BoxBessel B := by
  classical
  -- Adapted: the class bounds carry a general derivative sequence `B.A` (o084 x0326).
  let G : ℕ → ℝ := B.A
  have hR : 0 ≤ B.R := le_trans zero_le_one hB.2.2.2.2.1
  obtain ⟨C, hC, hCoherence⟩ := SmoothMoving.exists_coherence B.R B.a₀ 1 G B.M B.M
    hR hB.1 B.J B.J
  refine ⟨C, hC, ?_⟩
  intro S hS k 𝒪 hbox 𝒯 d
  rcases hS with ⟨hε, hε1, hlam, hHPlo, hHPhi, htlo, htHP, hPhase,
    hcols, hseps, hη, hcolt, hsept, hψ⟩
  have hlam0 : 0 < S.lam := by linarith
  have hρ0 : 0 < S.ρ0 := Real.rpow_pos_of_pos hlam0 _
  have hρ01 : S.ρ0 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlam.le (by norm_num)
  have hρt : 0 < S.ρt := TimeScales.radius_pos hlam0 hε S.t
  have hρt1 : S.ρt ≤ 1 := TimeScales.radius_le_one hlam0 hε hε1 htHP
  have hσt : (S.lam * S.ρt)⁻¹ = S.σt := TimeScales.position_radius hlam0 hε S.t
  have hρ0inv : (S.lam * S.ρ0)⁻¹ = S.ρ0 := by
    apply inv_eq_of_mul_eq_one_right
    have hh := TimeScales.uncertainty hlam0 hε 0
    simpa [TimeScales.radius, PacketSystem.ρ0, pow_two, mul_assoc] using hh
  by_cases hO : 𝒪 = ∅
  · simp only [hO, sum_empty]
    positivity
  obtain ⟨O₀, hO₀⟩ := Finset.nonempty_iff_ne_empty.mpr hO
  let cb := S.boxCenter k
  have hcb : cb ∈ Set.Icc (0 : ℝ) 1 := by
    change TimeBoxes.center S.nt k ∈ Set.Icc (0 : ℝ) 1
    rw [← hbox O₀ hO₀]
    exact TimeBoxes.center_mem S.nt (hψ O₀).1
  let e : Fin (Fintype.card {O // O ∈ 𝒪}) ≃ {O // O ∈ 𝒪} :=
    (Fintype.equivFin {O // O ∈ 𝒪}).symm
  let co : Fin S.n → ℂ := fun i => if i ∈ 𝒯 then d i else 0
  let cols : Fin S.n → Fin B.J := fun i => ⟨S.col i, hcols i⟩
  let colt : Fin (Fintype.card {O // O ∈ 𝒪}) → Fin B.J :=
    fun i => ⟨S.scol (e i).val, hcolt _⟩
  have hphase' : SmoothBessel.Phase B.a₀ G S.σ S.ζ S.Φ :=
    ⟨hPhase.2.2.1, fun v p u => (hPhase.2.2.2.2.1 v p u).1,
      hPhase.2.2.2.2.2.1, hPhase.2.2.2.2.2.2⟩
  have hwins (i : Fin S.n) : IsModelWindow B.R B.M (S.η i) :=
    ⟨(hη i).2.2.1, (hη i).2.2.2.1, (hη i).2.2.2.2⟩
  have hwint (i : Fin (Fintype.card {O // O ∈ 𝒪})) :
      IsModelWindow B.R B.M (S.ψ (e i).val) :=
    ⟨(hψ _).2.2.2.1, (hψ _).2.2.2.2.1, (hψ _).2.2.2.2.2⟩
  have hsource : ∀ i j, i ≠ j → cols i = cols j →
      S.ρ0 ≤ ‖S.V i - S.V j‖ ∨ (S.lam * S.ρ0)⁻¹ ≤ ‖S.X i - S.X j‖ := by
    intro i j hij hc
    rw [hρ0inv]
    exact hseps i j hij (congrArg Fin.val hc)
  have htarget : ∀ i j, i ≠ j → colt i = colt j →
      S.ρt ≤ ‖S.W (e i).val - S.W (e j).val‖ ∨
      (S.lam * S.ρt)⁻¹ ≤ ‖(S.Y (e i).val + (cb - S.c (e i).val) • S.W (e i).val) -
        (S.Y (e j).val + (cb - S.c (e j).val) • S.W (e j).val)‖ := by
    intro i j hij hc
    have heij : (e i).val ≠ (e j).val := by
      intro hh
      exact hij (e.injective (Subtype.ext hh))
    have hb : S.box (S.c (e i).val) = S.box (S.c (e j).val) :=
      (hbox _ (e i).property).trans (hbox _ (e j).property).symm
    have hh := hsept (e i).val (e j).val heij (congrArg Fin.val hc) hb
    simpa only [PacketSystem.refPos, hbox _ (e i).property,
      hbox _ (e j).property, ← hσt, cb] using hh
  have hclose (i : Fin (Fintype.card {O // O ∈ 𝒪})) :
      |S.lam * S.ρt ^ 2 * (S.c (e i).val - cb)| ≤ 1 := by
    have hh := TimeScales.box_uncertainty hlam0 hε S.t (hψ (e i).val).1
    have hb : TimeBoxes.index S.nt (S.c (e i).val) = k := hbox _ (e i).property
    change |S.lam * S.ρt ^ 2 *
      (S.c (e i).val - TimeBoxes.center S.nt (TimeBoxes.index S.nt (S.c (e i).val)))| ≤ 1 at hh
    simpa only [hb, cb, TimeBoxes.center, PacketSystem.boxCenter] using hh
  have hsyn : scaleSynthesis S.Φ S.lam (1 / 2) S.ρ0 S.V S.X S.η co = S.superpos 𝒯 d := by
    funext v
    calc
      _ = ∑ i ∈ 𝒯, co i * modelAtom S.Φ S.lam (1 / 2) S.ρ0 (S.V i) (S.X i) (S.η i) v := by
        apply (sum_subset (subset_univ 𝒯) _).symm
        intro i hi hn
        simp [co, hn]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        simp only [co, if_pos hi, modelAtom, PacketSystem.atom, Complex.ofReal_inv]
  have hcoef : (∑ i, ‖co i‖ ^ 2) = ∑ i ∈ 𝒯, ‖d i‖ ^ 2 := by
    calc
      _ = ∑ i ∈ 𝒯, ‖co i‖ ^ 2 := by
        apply (sum_subset (subset_univ 𝒯) _).symm
        intro i hi hn
        simp [co, hn]
      _ = _ := sum_congr rfl fun i hi => by simp [co, hi]
  have hpair (O : Fin S.m) : ‖S.pairing O (S.superpos 𝒯 d)‖ =
      S.ρt⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
        S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.superpos 𝒯 d v‖ := by
    rw [PacketSystem.pairing, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hρt.le)]
  have hh := hCoherence S.lam hlam0 S.σ hPhase.1 S.ζ S.Φ hphase'
    (1 / 2) cb (by constructor <;> norm_num) hcb S.ρ0 S.ρt hρ0 hρ01 hρt hρt1
    S.n S.V S.X S.η co cols hsource hwins
    (Fintype.card {O // O ∈ 𝒪}) (fun i => S.c (e i).val)
    (fun i => S.W (e i).val) (fun i => S.Y (e i).val) (fun i => S.ψ (e i).val) colt
    (fun i => (hψ _).1) hclose htarget hwint
  simp_rw [hsyn, ← hpair] at hh
  have hsum : (∑ i, ‖S.pairing (e i).val (S.superpos 𝒯 d)‖ ^ 2) =
      ∑ O ∈ 𝒪, ‖S.pairing O (S.superpos 𝒯 d)‖ ^ 2 :=
    (e.sum_comp (fun O => ‖S.pairing O.val (S.superpos 𝒯 d)‖ ^ 2)).trans
      (Finset.sum_coe_sort 𝒪 (fun O => ‖S.pairing O (S.superpos 𝒯 d)‖ ^ 2))
  rwa [hsum, hcoef] at hh

end Submission.Obl.br3_packet_preliminary_rate
