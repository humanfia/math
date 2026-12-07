import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Stable
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
open WeierstrassCurve.Affine
/-- The two lines on the middle curve are the images of the given cyclic group
and of the full seven-torsion. Their intersection cannot contain the image of P. -/
theorem middle_lines {E W : WeierstrassCurve ℚ} [DecidableEq K] {P : Geom E}
    (hp : addOrderOf P = 49) (hs : Stable P)
    (hseven : Nat.card {Q : Geom E // (7 : ℕ) • Q = 0} = 49)
    (φ : Geom E →+ Geom W) (hφ : φ.ker = AddSubgroup.zmultiples (7 • P))
    (hequiv : ∀ (σ : K ≃ₐ[ℚ] K) (Q : Geom E),
      Point.map σ.toAlgHom (φ Q) = φ (Point.map σ.toAlgHom Q)) :
    ∃ U V : Geom W, addOrderOf U = 7 ∧ addOrderOf V = 7 ∧
      U ∉ AddSubgroup.zmultiples V ∧ Stable U ∧ Stable V := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let T := (nsmulAddMonoidHom (α := Geom E) 7).ker
  let g := φ.comp T.subtype
  have hR : addOrderOf (7 • P) = 7 := by
    rw [addOrderOf_nsmul_of_dvd (by decide) (by rw [hp]; decide), hp]
  have hRT : AddSubgroup.zmultiples (7 • P) ≤ T :=
    AddSubgroup.zmultiples_le.mpr (addOrderOf_eq_prime_iff.mp hR).1
  have hker : g.ker = (AddSubgroup.zmultiples (7 • P)).addSubgroupOf T := by
    ext a
    change φ (a : Geom E) = 0 ↔ (a : Geom E) ∈ AddSubgroup.zmultiples (7 • P)
    rw [← hφ]; rfl
  have hkerCard : Nat.card g.ker = 7 := by
    rw [hker, Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hRT).toEquiv,
      Nat.card_zmultiples,hR]
  have hcard := AddSubgroup.card_ker_mul_card_range g
  change Nat.card g.ker * Nat.card g.range = Nat.card T at hcard
  change Nat.card T = 49 at hseven
  rw [hkerCard,hseven] at hcard
  have hM : Nat.card g.range = 7 := by omega
  let : IsAddCyclic g.range := isAddCyclic_of_prime_card hM
  obtain ⟨V,hV⟩ := IsAddCyclic.exists_generator (α := g.range)
  have hg : AddSubgroup.zmultiples (V : Geom W) = g.range := by
    refine le_antisymm (AddSubgroup.zmultiples_le.mpr V.property) ?_
    intro Q hQ
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hV ⟨Q,hQ⟩)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k,congrArg Subtype.val hk⟩
  have hn : φ P ∉ g.range := by
    rintro ⟨Q,he⟩
    have hk : P - (Q : Geom E) ∈ φ.ker := by
      change φ (P - Q.val) = 0
      rw [map_sub, show φ Q.val = φ P from he, sub_self]
    rw [hφ] at hk
    have hz : (7 : ℕ) • (P-Q.val) = 0 := hRT hk
    rw [nsmul_sub,show (7 : ℕ) • Q.val = 0 from Q.property,sub_zero] at hz
    exact (addOrderOf_eq_prime_iff.mp hR).2 hz
  have hkill : (7 : ℕ) • φ P = 0 := by
    rw [← map_nsmul]
    exact (φ.mem_ker.mp (hφ ▸ AddSubgroup.mem_zmultiples (7 • P)))
  refine ⟨φ P,V,addOrderOf_eq_prime hkill (fun e => hn (e ▸ g.range.zero_mem)),?_,
    by rwa [hg],?_,?_⟩
  · rw [← Nat.card_zmultiples,hg,hM]
  · intro σ
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hs σ)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [hequiv,← hk,map_zsmul]⟩
  · intro σ
    rw [hg]
    obtain ⟨Q,hQ⟩ := V.property
    change φ Q.val = V.val at hQ
    have hz : (7 : ℕ) • Point.map σ.toAlgHom Q.val = 0 := by
      rw [← map_nsmul,show (7 : ℕ) • Q.val = 0 from Q.property,_root_.map_zero]
    exact ⟨⟨Point.map σ.toAlgHom Q.val,hz⟩, by change φ _ = Point.map σ.toAlgHom V.val; rw [← hQ,hequiv]; rfl⟩
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
