import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.CosetQuotient
import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryFrobenius
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinFibers
namespace Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
namespace FlagChain
open AlgebraicGeometry CategoryTheory MonObj GrpObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {A B C : AbelianScheme baseQ}
/-- Inclusion of the geometric kernels suffices for a group homomorphism to
factor through a finite étale quotient. -/
theorem descend (u : A.group ⟶ B.group) [IsFinite u.hom.hom.left] [Etale u.hom.hom.left]
    [Surjective u.hom.hom.left] (v : A.group ⟶ C.group) (h : (onPoints u).ker ≤ (onPoints v).ker) :
    ∃ s : B.group ⟶ C.group, u ≫ s = v := by
  have := B.smooth
  have := C.smooth
  have := C.proper
  have fibers (x y : Points A.group.X) (e : x ≫ u.hom.hom = y ≫ u.hom.hom) :
      x ≫ v.hom.hom = y ≫ v.hom.hom := by
    let a : geometricGroup A := Additive.ofMul x
    let b : geometricGroup A := Additive.ofMul y
    have hxy : a - b ∈ (onPoints u).ker := by
      change onPoints u (a - b) = 0
      rw [map_sub,sub_eq_zero]
      exact e
    change onPoints v a = onPoints v b
    exact sub_eq_zero.mp ((onPoints v).map_sub a b ▸ h hxy : onPoints v a - onPoints v b = 0)
  obtain ⟨s,hs,_⟩ := Submission.Lib.GeometricDivisorDescent.descend_from_smooth_cover u.hom.hom v.hom.hom
    fibers
  have hpt : η[B.group.X] ≫ s = η[C.group.X] := by
    rw [← IsMonHom.one_hom u.hom.hom, Category.assoc, hs, IsMonHom.one_hom]
  have := Submission.Lib.AbelianRigidity.isMonHom_of_pointed_abelianScheme (A := B) (B := C) s hpt
  exact ⟨Grp.homMk s, Grp.hom_ext _ _ hs⟩
private theorem epi_group (u : A.group ⟶ B.group) [Flat u.hom.hom.left] [Surjective u.hom.hom.left] :
    Epi u := by
  have := Flat.epi_of_flat_of_surjective u.hom.hom.left
  have := Over.epi_of_epi_left u.hom.hom
  exact (Grp.forget _).epi_of_epi_map (inferInstanceAs (Epi u.hom.hom))
private theorem transfer_character {G D T : Type*} [AddGroup G] [AddGroup D] [AddGroup T]
    (π : G →+ D) (surj : Function.Surjective π) (f : G →+ T) (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 ↔ π x = 0) :
    ∃ g : D →+ T, Function.Surjective g ∧ Function.Injective g ∧ ∀ x, g (π x) = f x := by
  have h : π.ker ≤ f.ker := fun x hx ↦ (hk x).mpr hx
  let s := Function.surjInv surj
  have hs := Function.rightInverse_surjInv surj
  let g := π.liftOfRightInverseAux s hs f h
  have eq (x) : g (π x) = f x := π.liftOfRightInverseAux_comp_apply s hs f h x
  refine ⟨g, fun z ↦ ?_, (g.ker_eq_bot_iff.mp ?_), eq⟩
  · obtain ⟨x,rfl⟩ := hf z
    exact ⟨π x,eq x⟩
  · apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y,rfl⟩ := surj x
    exact (hk y).mp ((eq y).symm.trans hx)
/-- Each character of two adjacent geometric kernels descends to the actual
kernel of the isogeny between their quotient varieties. -/
theorem layer {ℓ : ℕ} (q : A.group ⟶ B.group) [Surjective q.hom.hom.left] (s : B.group ⟶ C.group)
    (h : IsLayer ℓ (onPoints q).ker (onPoints (q ≫ s)).ker) :
    IsLayer ℓ ⊥ (onPoints s).ker := by
  let V := (onPoints (q ≫ s)).ker
  let K := (onPoints s).ker
  let π : V →+ K := ((onPoints q).comp V.subtype).codRestrict K (fun x ↦ x.property)
  have surj : Function.Surjective π := by
    intro y
    obtain ⟨x,hx⟩ := EisensteinFibers.onPoints_surjective q y.val
    have hk : onPoints s (onPoints q x) = 0 := hx ▸ y.property
    exact ⟨⟨x,hk⟩,Subtype.ext hx⟩
  have zero (x : V) : π x = 0 ↔ x.val ∈ (onPoints q).ker := Subtype.ext_iff
  obtain ⟨_,st,chars⟩ := h
  refine ⟨bot_le,fun σ x hx ↦ ?_,?_⟩
  · change onPoints s (galois B σ x) = 0
    rw [← PrimaryFrobenius.natural, show onPoints s x = 0 from hx, map_zero]
  · have lift (σ : Galois) (x y : K) (hxy : y.val = galois B σ x.val) :
        ∃ a b : V, π a = x ∧ π b = y ∧ b.val = galois A σ a.val := by
      obtain ⟨a,rfl⟩ := surj x
      exact ⟨a, ⟨_,st σ _ a.property⟩, rfl, Subtype.ext ((PrimaryFrobenius.natural q σ a.val).symm.trans hxy.symm),rfl⟩
    rcases chars with ⟨f,hf,hk,act⟩ | ⟨f,hf,hk,act⟩
    · obtain ⟨g,hg,inj,eq⟩ := transfer_character π surj f hf fun x ↦ (hk x).trans (zero x).symm
      left
      refine ⟨g,hg,fun x ↦ ?_,fun σ x y hxy ↦ ?_⟩
      · exact ⟨fun h ↦ congrArg Subtype.val (inj (h.trans g.map_zero.symm)),
          fun h ↦ (show x = 0 from Subtype.ext h) ▸ g.map_zero⟩
      · obtain ⟨a,b,rfl,rfl,e⟩ := lift σ x y hxy
        rw [eq,eq,act σ a b e]
    · obtain ⟨g,hg,inj,eq⟩ := transfer_character π surj f hf fun x ↦ (hk x).trans (zero x).symm
      right
      refine ⟨g,hg,fun x ↦ ?_,fun σ x y hxy ↦ ?_⟩
      · exact ⟨fun h ↦ congrArg Subtype.val (inj (h.trans g.map_zero.symm)),
          fun h ↦ (show x = 0 from Subtype.ext h) ▸ g.map_zero⟩
      · obtain ⟨a,b,rfl,rfl,e⟩ := lift σ x y hxy
        rw [eq,eq]
        exact act σ a b e
/-- A flag of the geometric kernel yields an actual chain of rational
abelian isogenies, with the induced characters on the successive kernels. -/
theorem exists_chain (A : AbelianScheme baseQ) (h : A.group ⟶ A.group) (ℓ : ℕ)
    (hf : IsFinite h.hom.hom.left) (hs : Surjective h.hom.hom.left) (flag : HasKernelFlag h ℓ) :
    ∃ (n : ℕ) (C : ℕ → AbelianScheme baseQ) (q : ∀ i, A.group ⟶ (C i).group)
      (s : ∀ i, (C i).group ⟶ (C (i+1)).group) (e : (C n).group ≅ A.group),
      IsIso (q 0) ∧ q n ≫ e.hom = h ∧
      (∀ i, IsFinite (s i).hom.hom.left ∧ Surjective (s i).hom.hom.left) ∧
      ∀ i < n, q i ≫ s i = q (i+1) ∧ IsLayer ℓ ⊥ (onPoints (s i)).ker := by
  obtain ⟨n,V,hzero,hend,steps⟩ := flag
  have := Isogeny.etale_isogeny A A h
  let W (i : ℕ) := V (min i n)
  have mono : Monotone W := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i < n
    · simpa only [W,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)] using (steps i hi).1
    · simp only [W,min_eq_right (Nat.le_of_not_gt hi),min_eq_right (by omega : n ≤ i+1),le_refl]
  have upper (i) : W i ≤ (onPoints h).ker := by
    rw [← hend]
    simpa only [W, min_self, min_assoc] using mono (min_le_right i n)
  have stable (i) : ∀ σ : Galois, ∀ x ∈ W i, galois A σ x ∈ W i := by
    cases e : min i n with
    | zero =>
      simp only [W,e,hzero,AddSubgroup.mem_bot]
      intro σ x hx
      rw [hx,map_zero]
    | succ a =>
      have ha : a < n := by have := min_le_right i n; omega
      simpa only [W,e] using (steps a ha).2.1
  choose C q r triangle fq etq sq fr etr sr ker using
    fun i : ℕ ↦ CosetQuotient.exists_isogeny h (W i) (upper i) (stable i)
  have factor (i : ℕ) : ∃ s : (C i).group ⟶ (C (i+1)).group, q i ≫ s = q (i+1) := by
    have := fq i
    have := etq i
    have := sq i
    exact descend (q i) (q (i+1)) (by rw [ker,ker]; exact mono (Nat.le_succ i))
  choose s step using factor
  have epi (i : ℕ) : Epi (q i) := by have := etq i; have := sq i; exact epi_group (q i)
  have hi₀ : IsIso (q 0) := by
    have := fq 0
    have := etq 0
    have := sq 0
    obtain ⟨v,hv⟩ := descend (q 0) (𝟙 A.group) (by rw [ker]; simp [W,hzero])
    refine ⟨v,hv,(cancel_epi (q 0)).mp ?_⟩
    rw [← Category.assoc,hv,Category.id_comp,Category.comp_id]
  obtain ⟨b,hb⟩ := descend h (q n) (by rw [ker]; simp [W,hend])
  have := epi_group h
  let e : (C n).group ≅ A.group := {
    hom := r n
    inv := b
    hom_inv_id := (cancel_epi (q n)).mp (by rw [← Category.assoc,triangle,hb,Category.comp_id])
    inv_hom_id := (cancel_epi h).mp (by rw [← Category.assoc,hb,triangle,Category.comp_id]) }
  refine ⟨n,C,q,s,e,hi₀,triangle n,fun i ↦ ?_,fun i hi ↦ ⟨step i,?_⟩⟩
  · have a : s i ≫ r (i+1) = r i := (cancel_epi (q i)).mp (by rw [← Category.assoc, step,triangle,triangle])
    have : IsFinite ((s i).hom.hom.left ≫ (r (i+1)).hom.hom.left) :=
      by
        change IsFinite (s i ≫ r (i+1)).hom.hom.left
        rw [a]
        exact fr i
    have := fr (i+1)
    have surj : Surjective ((q i).hom.hom.left ≫ (s i).hom.hom.left) :=
      by
        change Surjective (q i ≫ s i).hom.hom.left
        rw [step]
        exact sq _
    exact ⟨IsFinite.of_comp _ (r (i+1)).hom.hom.left,
      ⟨Function.Surjective.of_comp (show Function.Surjective ((s i).hom.hom.left ∘ (q i).hom.hom.left) from surj.1)⟩⟩
  · have := sq i
    apply layer (q i)
    rw [step,ker,ker]
    simpa only [W,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)] using steps i hi
end
end FlagChain
end Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
