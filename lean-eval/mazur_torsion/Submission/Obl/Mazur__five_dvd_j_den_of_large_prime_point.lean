import Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point.Residues
import Submission.Lib.TateNormalForm.ChangePoints
namespace Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point
open WeierstrassCurve
local instance primeFiveForLocalModel : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Integral abscissas force integral coefficients in the rescaled short equation.
Eliminating b between the neighbor identities makes the square of a translate of a
integral. The sum identity then gives 4b. -/
theorem integral_coefficients_of_abscissas {q : ℕ} [Fact q.Prime]
    (hfour : ‖(4 : ℚ_[q])‖ = 1) {G : Type*} [AddCommGroup G] {a b : ℚ_[q]}
    (z : G → ℤ_[q]) (h : AbscissaRelations a b (fun i => (z i : ℚ_[q])))
    {i j : G} (hi : i ≠ 0) (hj : j ≠ 0) (hd : i-j ≠ 0) (hs : i+j ≠ 0) :
    ∃ A B : ℤ_[q], (A : ℚ_[q]) = a ∧ (B : ℚ_[q]) = b := by
  obtain ⟨hu, hv⟩ := h.neighbors i j hi hj hd hs
  let c := (z i + z j)^2 - z i * z j
  let w := (z i - z j)^2 * (z (i+j) + (z i + z j)) * (z (i-j) + (z i + z j))
  have he : (a + c)^2 = (w : ℚ_[q]) := by
    dsimp only [c, w]
    push_cast
    linear_combination -hv - (↑(z i) + ↑(z j)) * hu
  have hn : ‖a + c‖^2 ≤ 1 := by rw [← norm_pow, he]; exact w.2
  let A : ℤ_[q] := ⟨a + c, by change ‖a + c‖ ≤ 1; nlinarith⟩ - c
  have hA : (A : ℚ_[q]) = a := by change a + (c : ℚ_[q]) - c = a; ring
  let v := (z i-z j)^2 * (z (i+j)+z (i-j)) - 2*(z i+z j)*(z i*z j+A)
  have hb : 4 * b = (v : ℚ_[q]) := by
    dsimp only [v]
    push_cast
    rw [hA, show (↑(2 : ℤ_[q]) : ℚ_[q]) = 2 by rfl]
    linear_combination -hu
  have hn' : ‖4 * b‖ ≤ 1 := by rw [hb]; exact v.2
  rw [norm_mul, hfour, one_mul] at hn'
  exact ⟨A, ⟨b, hn'⟩, hA, rfl⟩
/-- A finite prime-order abscissa sequence over ℚ₅, of order greater than twelve, forces
a pole of j. Normalize at a point of largest 5-adic norm, then reduce the identities. -/
theorem norm_j_gt_one_at_five {p : ℕ} [Fact p.Prime] (hp : 12 < p)
    {a b j : ℚ_[5]} {x : ZMod p → ℚ_[5]} (h : AbscissaRelations a b x)
    (hx₀ : x 0 = 0) (hx : ∃ i, x i ≠ 0) (hj : j*(4*a^3+27*b^2) = 6912*a^3) :
    1 < ‖j‖ := by
  classical
  by_contra! hjnorm
  obtain ⟨k, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖)
    (show (Finset.univ : Finset (ZMod p)).Nonempty from Finset.univ_nonempty)
  have hmax' (i : ZMod p) : ‖x i‖ ≤ ‖x k‖ := hmax i (Finset.mem_univ i)
  obtain ⟨u, hu⟩ := hx
  have hd : x k ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hu).trans_le (hmax' u))
  have hk : k ≠ 0 := fun h₀ => hd (h₀ ▸ hx₀)
  let z (i : ZMod p) : ℤ_[5] :=
    ⟨x i / x k, by change ‖x i / x k‖ ≤ 1; rw [norm_div]; exact div_le_one_of_le₀ (hmax' i) (norm_nonneg _)⟩
  have hz : z k = 1 := Subtype.ext (div_self hd)
  obtain ⟨i, l, hi, hl, hsub, hadd, -⟩ :=
    exists_residue_collision (q := 5) (by omega : 2*(5+1) < p) (fun t => (z t).toZMod)
  have hfour : ‖(4 : ℚ_[5])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (n := 4)).mpr (by decide)
  obtain ⟨A, B, hA, hB⟩ := integral_coefficients_of_abscissas hfour z (h.rescale hd) hi hl hsub hadd
  let J : ℤ_[5] := ⟨j, hjnorm⟩
  have he : J * (4*A^3+27*B^2) = 6912*A^3 := by
    apply PadicInt.coe_inj.mp
    push_cast
    change j * (4*(A : ℚ_[5])^3 + 27*(B : ℚ_[5])^2) = 6912*(A : ℚ_[5])^3
    rw [hA, hB]
    field_simp [hd]
    linear_combination hj
  have hzrel : AbscissaRelations A B z := by
    apply AbscissaRelations.of_map PadicInt.Coe.ringHom Subtype.coe_injective
    change AbscissaRelations (A : ℚ_[5]) (B : ℚ_[5]) _
    rw [hA, hB]
    exact h.rescale hd
  exact no_normalized_residues_at_five hp (j := J.toZMod) (hzrel.map PadicInt.toZMod)
    (by simpa [map_ofNat] using congrArg PadicInt.toZMod he) hk (by rw [hz, map_one])
/-- Over ℚ an order greater than twelve that is prime requires a denominator divisible
by 5 in the j-invariant. This includes all curves with good reduction at 5 in its
contrapositive, and also those with potentially good reduction there. -/
theorem five_dvd_j_den_of_large_prime_order (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (hprime : (addOrderOf P).Prime) (hlarge : 12 < addOrderOf P) :
    5 ∣ E.j.den := by
  classical
  let p := addOrderOf P
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨C, hshort⟩ := E.exists_variableChange_isShortNF
  let W := C • E
  let : W.IsShortNF := hshort
  let T := AddSubgroup.zmultiples P
  let e := (ZMod.ringEquivCongr (Nat.card_zmultiples P).symm).toAddEquiv.trans
    (zmodAddCyclicAddEquiv (G := T) inferInstance)
  let v := Submission.Lib.TateNormalForm.variableChangePointEquiv C E
  let f : ZMod p →+ W.toAffine.Point := v.symm.toAddMonoidHom.comp (T.subtype.comp e.toAddMonoidHom)
  have hf : Function.Injective f := v.symm.injective.comp (Subtype.coe_injective.comp e.injective)
  let x (i : ZMod p) := ((abscissa (f i) : ℚ) : ℚ_[5])
  have hrel := (abscissaRelations_of_embedding f hf).map (Rat.castHom ℚ_[5])
  have hx₀ : x 0 = 0 := by simp [x, abscissa]
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! hz
    obtain ⟨i, l, hi, hl, hd, hs, -⟩ :=
      exists_residue_collision (q := 5) (by omega : 2*(5+1) < p) (fun _ => 0)
    have heq : abscissa (f i) = abscissa (f l) := by
      exact (Rat.castHom ℚ_[5]).injective ((hz i).trans (hz l).symm)
    have hn' {t : ZMod p} (ht : t ≠ 0) : f t ≠ 0 := fun h => ht (hf (h.trans f.map_zero.symm))
    rcases (abscissa_eq_iff (hn' hi) (hn' hl)).mp heq with h | h
    · exact hd (sub_eq_zero.mpr (hf h))
    · rw [← map_neg] at h
      exact hs (add_eq_zero_iff_eq_neg.mpr (hf h))
  have hj : W.j * (4*W.a₄^3 + 27*W.a₆^2) = 6912*W.a₄^3 := by
    have hΔ := W.Δ'.ne_zero
    rw [W.coe_Δ', W.Δ_of_isShortNF] at hΔ
    exact (eq_div_iff (right_ne_zero_of_mul hΔ)).mp W.j_of_isShortNF
  have hnorm : 1 < ‖(W.j : ℚ_[5])‖ :=
    norm_j_gt_one_at_five hlarge hrel hx₀ hn (by simpa [map_ofNat] using congrArg (Rat.castHom ℚ_[5]) hj)
  rw [show W.j = E.j from variableChange_j E C] at hnorm
  by_contra hd
  exact hnorm.not_ge (Padic.norm_rat_le_one hd)
end Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point
/-- A rational point of prime order greater than twelve forces a pole of j at 5. -/
theorem Submission.Mazur.five_dvd_j_den_of_large_prime_point :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : WeierstrassCurve.Affine.Point E),
      Nat.Prime (addOrderOf P) → 12 < addOrderOf P → 5 ∣ E.j.den :=
  Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point.five_dvd_j_den_of_large_prime_order
