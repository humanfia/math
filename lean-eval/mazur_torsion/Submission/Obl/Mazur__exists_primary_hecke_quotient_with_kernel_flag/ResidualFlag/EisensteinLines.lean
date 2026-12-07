import Mathlib
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
noncomputable section
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V]
private theorem kernel_fixed_mem (ρ : Representation (ZMod ℓ) G V) (χ : G →* (ZMod ℓ)ˣ) (g : G)
    {v : V} (hv : v ∈ (Representation.invariants (ρ.comp χ.ker.subtype))) : ρ g v ∈ (Representation.invariants (ρ.comp χ.ker.subtype)) := by
  intro n
  let j := g⁻¹ * n.val * g
  have hj : j ∈ χ.ker := by simp [j,MonoidHom.mem_ker,MonoidHom.mem_ker.mp n.property]
  have ha := hv ⟨j,hj⟩
  change ρ j v = v at ha
  change ρ n.val (ρ g v) = ρ g v
  calc ρ n.val (ρ g v) = ρ (n.val * g) v := by rw [map_mul]; rfl
       _ = ρ (g * j) v := by simp [j,mul_assoc]
       _ = ρ g v := by rw [map_mul,mul_apply_eq_comp,ha]
private theorem exists_nonzero_kernel_fixed [Nontrivial V] [Module.Finite (ZMod ℓ) V]
    (ρ : Representation (ZMod ℓ) G V) (χ : G →* (ZMod ℓ)ˣ) (hp : IsPGroup ℓ χ.ker) :
    ∃ v ∈ (Representation.invariants (ρ.comp χ.ker.subtype)), v ≠ 0 := by
  let : MulAction χ.ker V :=
    { smul := fun n x ↦ ρ n.val x
      one_smul := fun x ↦ by change ρ 1 x = x; simp
      mul_smul := fun a b x ↦ by change ρ (a.val*b.val) x = _; rw [map_mul]; rfl }
  have hz : (0:V) ∈ MulAction.fixedPoints χ.ker V := fun i ↦ (ρ i.val).map_zero
  have hd : ℓ ∣ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  let : Finite V := Nat.finite_of_card_ne_zero (by rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod]; exact pow_ne_zero _ hℓ.out.ne_zero)
  obtain ⟨v,hv,hn⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hd hz
  exact ⟨v,hv,hn.symm⟩
private theorem exists_killed_mem (W : Submodule (ZMod ℓ) V) (T : Module.End (ZMod ℓ) V)
    (hW : ∀ v ∈ W, T v ∈ W) (h : IsNilpotent T) (hn : ∃ v ∈ W, v ≠ 0) :
    ∃ v ∈ W, v ≠ 0 ∧ T v = 0 := by
  by_contra! hc
  obtain ⟨v,hv,hv0⟩ := hn
  have HH (n : ℕ) : (T^n) v ∈ W ∧ (T^n) v ≠ 0 := by
    induction n with
    | zero => simpa using And.intro hv hv0
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact ⟨hW _ ih.1,hc _ ih.1 ih.2⟩
  obtain ⟨n,hn⟩ := h
  exact (HH n).2 (by rw [hn]; rfl)
private theorem eigen_for_all (ρ : Representation (ZMod ℓ) G V) (χ ψ : G →* (ZMod ℓ)ˣ)
    (hker : χ.ker ≤ ψ.ker) {F : G} (gen : ∀ a, a ∈ Subgroup.zpowers (χ F))
    {v : V} (hv : v ∈ (Representation.invariants (ρ.comp χ.ker.subtype)))
    (he : ρ F v = (ψ F).val • v) : ∀ g, ρ g v = (ψ g).val • v := by
  intro g
  obtain ⟨n,hn⟩ : χ g ∈ Submonoid.powers (χ F) := mem_powers_iff_mem_zpowers.mpr (gen (χ g))
  let u := (F^n)⁻¹ * g
  have hu : u ∈ χ.ker := by simp [u,MonoidHom.mem_ker,hn]
  have e : F^n*u=g := by simp [u]
  have hfix := hv ⟨u,hu⟩
  change ρ u v = v at hfix
  have hpow (k : ℕ) : ρ (F^k) v = ((ψ F).val ^ k) • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]
  calc ρ g v = ρ (F^n) v := by nth_rw 1 [← e]; rw [map_mul,mul_apply_eq_comp,hfix]
       _ = ((ψ F).val ^ n) • v := hpow n
       _ = (ψ g).val • v := by rw [← e, map_mul, MonoidHom.mem_ker.mp (hker hu), mul_one,map_pow,Units.val_pow_eq_pow_val]
/-- A nonzero characteristic-ℓ representation with ℓ-group cyclotomic kernel
has a constant or cyclotomic stable line if the Eisenstein polynomial of one
lift of a generator acts nilpotently. -/
theorem exists_eisenstein_vector [Nontrivial V] [Module.Finite (ZMod ℓ) V]
    (ρ : Representation (ZMod ℓ) G V) (χ : G →* (ZMod ℓ)ˣ) (hp : IsPGroup ℓ χ.ker)
    (F : G) (gen : ∀ a, a ∈ Subgroup.zpowers (χ F))
    (hn : IsNilpotent ((ρ F - 1) * (ρ F - (χ F).val • 1))) :
    ∃ v : V, v ≠ 0 ∧ ((∀ g, ρ g v = v) ∨ ∀ g, ρ g v = (χ g).val • v) := by
  let W := (Representation.invariants (ρ.comp χ.ker.subtype))
  let T := ρ F
  let a := (χ F).val
  have hs (v) (hv : v ∈ W) : (T-a • 1) v ∈ W := by
    change T v - a • v ∈ W
    exact W.sub_mem (kernel_fixed_mem ρ χ F hv) (W.smul_mem a hv)
  have ht (v) (hv : v ∈ W) : ((T-1)*(T-a • 1)) v ∈ W := by
    let w := (T-a • 1) v
    change T w - w ∈ W
    exact W.sub_mem (kernel_fixed_mem ρ χ F (hs _ hv)) (hs _ hv)
  obtain ⟨v,hv,hv0,hkill⟩ := exists_killed_mem W _ ht hn (exists_nonzero_kernel_fixed ρ χ hp)
  by_cases hh : (T-a • 1) v = 0
  · refine ⟨v,hv0,Or.inr (eigen_for_all ρ χ χ le_rfl gen hv ?_)⟩
    exact sub_eq_zero.mp hh
  · let w := (T-a • 1) v
    have he : ρ F w = w := sub_eq_zero.mp hkill
    refine ⟨w,hh,Or.inl ?_⟩
    have hw : w ∈ W := hs _ hv
    simpa only [MonoidHom.one_apply,Units.val_one,one_smul] using
      eigen_for_all ρ χ 1 (by simp) gen hw (by simpa only [MonoidHom.one_apply,Units.val_one,one_smul] using he)
/-- The Eisenstein nilpotence relation descends to every invariant quotient. -/
theorem nilpotent_eisenstein_quotient (ρ : Representation (ZMod ℓ) G V)
    (S : Subrepresentation ρ) (F : G) (a : ZMod ℓ)
    (h : IsNilpotent ((ρ F-1)*(ρ F-a • 1))) :
    IsNilpotent ((S.quotient F-1)*(S.quotient F-a • 1)) := by
  let q := S.toSubmodule.mkQ
  let T := (ρ F-1)*(ρ F-a • 1)
  let U := (S.quotient F-1)*(S.quotient F-a • 1)
  have comm (v : V) : U (q v) = q (T v) := by
    change S.quotient F (S.quotient F (q v) - a • q v) - (S.quotient F (q v) - a • q v) =
      q (ρ F (ρ F v - a • v) - (ρ F v - a • v))
    have eq (w) : S.quotient F (q w) = q (ρ F w) := rfl
    simp only [map_sub,map_smul,eq]
  have hc (n : ℕ) (v : V) : (U^n) (q v) = q ((T^n) v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' U,mul_apply_eq_comp,ih,comm,pow_succ' T]; rfl
  obtain ⟨n,hn⟩ := h
  refine ⟨n,LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨v,rfl⟩ := S.toSubmodule.mkQ_surjective x
  change (U^n) (q v) = 0
  rw [hc,show T^n=0 from hn,LinearMap.zero_apply,map_zero]
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
