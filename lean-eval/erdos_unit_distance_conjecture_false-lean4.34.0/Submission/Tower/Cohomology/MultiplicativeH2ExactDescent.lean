import Submission.Tower.Cohomology.MultiplicativeH1Coboundary

/-!
# Explicit degree-two descent through a short exact sequence

This is the cochain form of the low-degree exact sequence
`H¹(G,C) → H²(G,A) → H²(G,B)`.  It is convenient for idèles: a primitive
in `B` is corrected by a lifted degree-zero cochain in `C`, after which all
of its values lie in `A`.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits

variable {G A B C : Type} [Group G]
  [CommGroup A] [CommGroup B] [CommGroup C]
  [MulDistribMulAction G A] [MulDistribMulAction G B]
  [MulDistribMulAction G C]

/-- If `1 → A → B → C → 1` is exact and equivariant, `H¹(G,C)=0`, and an
`A`-valued two-cocycle becomes a coboundary in `B`, then it was already a
coboundary in `A`. -/
theorem isMulCoboundary₂_of_exact_of_hOne_isZero
    (i : A →* B) (q : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hq : ∀ (g : G) (b : B), q (g • b) = g • q b)
    (hinj : Function.Injective i)
    (hsurj : Function.Surjective q)
    (hexact : ∀ b, q b = 1 ↔ ∃ a, i a = b)
    (c : G × G → A)
    (hzero : IsZero
      (groupCohomology (Rep.ofMulDistribMulAction G C) 1))
    (hcB : groupCohomology.IsMulCoboundary₂ (fun gh ↦ i (c gh))) :
    groupCohomology.IsMulCoboundary₂ c := by
  obtain ⟨b, hb⟩ := hcB
  let f : G → C := fun g ↦ q (b g)
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro g h
    have heq := congrArg q (hb g h)
    simp only [map_mul, map_div, hq] at heq
    rw [show q (i (c (g, h))) = 1 by
      exact (hexact (i (c (g, h)))).2 ⟨c (g, h), rfl⟩] at heq
    rw [div_mul_eq_mul_div, div_eq_one] at heq
    exact heq.symm
  obtain ⟨x, hx⟩ := isMulCoboundary₁_of_hOne_isZero f hf hzero
  obtain ⟨y, hy⟩ := hsurj x
  let d : G → B := fun g ↦ g • y / y
  have hqd (g : G) : q (d g) = f g := by
    simp only [d, map_div, hq, hy, f]
    exact hx g
  let b' : G → B := fun g ↦ b g / d g
  have hqb' (g : G) : q (b' g) = 1 := by
    simp only [b', map_div, hqd]
    change q (b g) / q (b g) = 1
    exact div_self' _
  choose a ha using fun g ↦ (hexact (b' g)).1 (hqb' g)
  refine ⟨a, ?_⟩
  intro g h
  apply hinj
  rw [map_mul, map_div, hi, ha, ha, ha]
  simp only [b']
  have hd : g • d h / d (g * h) * d g = 1 := by
    simp [d, mul_smul, div_eq_mul_inv, mul_comm,
      mul_left_comm, mul_assoc]
  rw [smul_div']
  calc
    (g • b h / (g • d h)) / (b (g * h) / d (g * h)) * (b g / d g) =
        (g • b h / b (g * h) * b g) /
          (g • d h / d (g * h) * d g) := by
            simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    _ = i (c (g, h)) / 1 := by rw [hb, hd]
    _ = i (c (g, h)) := div_one _

end Submission.Tower.Cohomology
