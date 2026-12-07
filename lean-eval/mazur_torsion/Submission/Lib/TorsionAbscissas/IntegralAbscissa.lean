import Mathlib
import Submission.Lib.TorsionAbscissas.AbscissaRelation
namespace Submission.Lib.TorsionAbscissas
open WeierstrassCurve WeierstrassCurve.Affine.Point IsLocalRing
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve K}
/-- A valuation test on a finite subgroup. The original Weierstrass equation
may even have singular reduction. -/
theorem mem_of_torsion (V : ValuationSubring K) (G : AddSubgroup W.toAffine.Point) [Finite G]
    (N : ℕ) (hN : (N : ResidueField V) ≠ 0) (hexp : ∀ g : G, N • g = 0)
    (h₂ : W.b₂ ∈ V) (h₄ : W.b₄ ∈ V) (h₆ : W.b₆ ∈ V) (h₈ : W.b₈ ∈ V)
    (g : G) : (g.val.xRep 0) ∈ V := by
  classical
  by_contra hn
  have hh : 1 < V.valuation (g.val.xRep 0) := lt_of_not_ge fun h ↦ hn (V.mem_of_valuation_le_one _ h)
  obtain ⟨a,_,hmax⟩ := Set.exists_max_image (Set.univ : Set G)
    (fun s ↦ V.valuation (s.val.xRep 0)) (Set.toFinite _) Set.univ_nonempty
  let m := a.val.xRep 0
  have hm : 1 < V.valuation m := hh.trans_le (hmax g (Set.mem_univ _))
  have hm₀ : m ≠ 0 := fun h ↦ by simp [h] at hm
  let d : V := ⟨m⁻¹,(V.mem_or_inv_mem m).resolve_left fun h ↦ hm.not_ge ((V.valuation_le_one_iff _).mpr h)⟩
  let red := residue V
  have hd : red d = 0 := (residue_eq_zero_iff _).mpr ((V.valuation_lt_one_iff d).mpr (by
    change V.valuation m⁻¹ < 1
    rwa [map_inv₀,inv_lt_one₀ (zero_lt_one.trans hm)]))
  let X (s : G) : V := if s = 0 then 1 else ⟨s.val.xRep 0 / m,
    V.mem_of_valuation_le_one _ (by
      rw [map_div₀,div_le_one₀ (zero_lt_one.trans hm)]
      exact hmax s (Set.mem_univ _))⟩
  let Z (s : G) : V := if s = 0 then 0 else 1
  let c (s : G) := if s = 0 then m else (1 : K)
  have repr (s : G) : ((X s : V) : K) = c s*(d:K)*s.val.xRep 0 ∧
      ((Z s : V) : K) = c s*s.val.xRep 1 := by
    rcases eq_or_ne s 0 with rfl | h
    · simp [X,Z,c,d,xRep_zero,hm₀]
    · have hs : s.val.xRep 1 = 1 := by
        have hv : s.val ≠ 0 := fun he ↦ h (Subtype.ext he)
        cases he : s.val with
        | zero => exact (hv he).elim
        | some => rfl
      simp [X,Z,c,d,h,hs,div_eq_inv_mul]
  let b₂ : V := ⟨W.b₂,h₂⟩
  let b₄ : V := ⟨W.b₄,h₄⟩
  let b₆ : V := ⟨W.b₆,h₆⟩
  let b₈ : V := ⟨W.b₈,h₈⟩
  have rel (s t : G) : Relation 0 0 0 0 (red (X s)) (red (Z s)) (red (X t)) (red (Z t))
      (red (X (s+t))) (red (Z (s+t))) (red (X (s-t))) (red (Z (s-t))) := by
    have h : Relation (d*b₂) (d^2*b₄) (d^3*b₆) (d^4*b₈) (X s) (Z s) (X t) (Z t)
        (X (s+t)) (Z (s+t)) (X (s-t)) (Z (s-t)) := by
      apply V.subtype_injective
      change Relation ((d:K)*W.b₂) ((d:K)^2*W.b₄) ((d:K)^3*W.b₆) ((d:K)^4*W.b₈)
        (X s:K) (Z s:K) (X t:K) (Z t:K) (X (s+t):K) (Z (s+t):K) (X (s-t):K) (Z (s-t):K)
      simp only [(repr _).1,(repr _).2]
      exact (point_relation s.val t.val).scale (d:K) (c s) (c t) (c (s+t)) (c (s-t))
    simpa [hd] using h.map red
  have ha : a ≠ 0 := by
    rintro rfl
    simp [m,xRep_zero] at hm
  have hXa : X a = 1 := by apply Subtype.ext; simp [X,ha,m,hm₀]
  let u (n : ℕ) := red (X (n • a))
  let v (n : ℕ) := red (Z (n • a))
  have hz (n : ℕ) : u n = 0 → v n ≠ 0 := by
    by_cases he : n • a = 0 <;> simp [u,v,X,Z,he]
  have hR (n : ℕ) : Relation 0 0 0 0 (u (n+1)) (v (n+1)) (u 1) (v 1)
      (u (n+2)) (v (n+2)) (u n) (v n) := by
    simpa [u,v,add_nsmul,two_nsmul,add_assoc] using rel ((n+1) • a) a
  have hp := (cusp_progression u v hz (by simp [u,X]) (by simp [v,Z])
    (by simp [u,hXa]) hR N).2
  have hZa : Z a = 1 := by simp [Z,ha]
  simp only [u,v,hexp,one_smul,hXa,hZa,map_one,div_one,mul_one] at hp
  simpa [X,Z,hN] using hp.symm
end
end Submission.Lib.TorsionAbscissas
