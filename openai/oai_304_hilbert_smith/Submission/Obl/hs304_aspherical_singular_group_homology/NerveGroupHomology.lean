import Mathlib

/-!
# Simplicial homology of the nerve of a group is group homology

For a group `G`, the simplicial chain complex of `nerve (SingleObj G)` with integral
coefficients is isomorphic to the complex of inhomogeneous chains of the trivial
representation `Rep.trivial ℤ G ℤ`. An `n`-simplex of the nerve is a string of `n`
composable arrows `a₀, …, aₙ₋₁` of `SingleObj G`; it corresponds to the inhomogeneous
chain `(a₀⁻¹, …, aₙ₋₁⁻¹)`. The inverses account for composition in `SingleObj G` being
`f ≫ g = g * f`.
-/

noncomputable section

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory Limits
open scoped Simplicial

namespace NerveGroup

variable {G : Type} [Group G]

/-- The group element of the arrow `a ⟶ b` of a string of arrows in `SingleObj G`. -/
def arr {n : ℕ} (x : ComposableArrows (SingleObj G) n) (a b : Fin (n + 1)) (h : a ≤ b) : G :=
  x.map (homOfLE h)

lemma arr_congr {n : ℕ} (x : ComposableArrows (SingleObj G) n) {a b a' b' : Fin (n + 1)}
    (h : a ≤ b) (h' : a' ≤ b') (ha : a.val = a'.val) (hb : b.val = b'.val) :
    arr x a b h = arr x a' b' h' := by
  obtain rfl : a = a' := Fin.ext ha
  obtain rfl : b = b' := Fin.ext hb
  rfl

lemma arr_trans {n : ℕ} (x : ComposableArrows (SingleObj G) n) (a b c : Fin (n + 1))
    (hab : a ≤ b) (hbc : b ≤ c) (hac : a ≤ c) :
    arr x a c hac = arr x b c hbc * arr x a b hab := by
  unfold arr
  rw [← SingleObj.comp_as_mul, ← x.map_comp]
  rfl

lemma arr_δ {n : ℕ} (x : (nerve (SingleObj G)) _⦋n + 1⦌) (i : Fin (n + 2))
    (a b : Fin (n + 1)) (h : a ≤ b) :
    arr ((nerve (SingleObj G)).δ i x) a b h =
      arr x (i.succAbove a) (i.succAbove b) (Fin.succAbove_le_succAbove_iff.mpr h) := by
  rfl

/-- The inhomogeneous coordinates of a simplex of the nerve of `SingleObj G`. -/
def enc {n : ℕ} (x : (nerve (SingleObj G)) _⦋n⦌) : Fin n → G :=
  fun k => (arr x k.castSucc k.succ (Fin.castSucc_le_succ k))⁻¹

/-- The simplex of the nerve of `SingleObj G` with given inhomogeneous coordinates. -/
def dec {n : ℕ} (g : Fin n → G) : (nerve (SingleObj G)) _⦋n⦌ :=
  ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star G) (fun k => (g k)⁻¹)

lemma eqToHom_singleObj {a b : SingleObj G} (h : a = b) : (eqToHom h : G) = 1 := by
  cases h; rfl

lemma enc_dec {n : ℕ} (g : Fin n → G) : enc (dec g) = g := by
  funext k
  have := ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => SingleObj.star G)
    (fun k => (g k)⁻¹) k.val k.isLt
  simp only [enc, arr]
  change ((dec g : ComposableArrows (SingleObj G) n).map' k.val (k.val + 1)
    (by omega) k.isLt : G)⁻¹ = g k
  rw [dec, this]
  simp

lemma dec_enc {n : ℕ} (x : (nerve (SingleObj G)) _⦋n⦌) : dec (enc x) = x := by
  refine ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun i hi => ?_)
  rw [dec, ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi]
  change (enc x ⟨i, hi⟩)⁻¹ = (eqToHom _ ≫ x.map' i (i + 1) ≫ eqToHom _ : G)
  simp only [SingleObj.comp_as_mul, eqToHom_singleObj, one_mul, mul_one, enc, inv_inv]
  rfl

lemma enc_δ_zero {n : ℕ} (x : (nerve (SingleObj G)) _⦋n + 1⦌) :
    enc ((nerve (SingleObj G)).δ 0 x) = fun k => enc x k.succ := by
  funext k
  simp only [enc, arr_δ]
  congr 1

lemma val_succAbove_succ_castSucc {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    ((j.succ.succAbove k.castSucc : Fin (n + 2)) : ℕ) =
      if (k : ℕ) ≤ (j : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp

lemma val_succAbove_succ_succ {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    ((j.succ.succAbove k.succ : Fin (n + 2)) : ℕ) =
      if (k : ℕ) < (j : ℕ) then (k : ℕ) + 1 else (k : ℕ) + 2 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp

lemma enc_δ_succ {n : ℕ} (x : (nerve (SingleObj G)) _⦋n + 1⦌) (j : Fin (n + 1)) :
    enc ((nerve (SingleObj G)).δ j.succ x) = Fin.contractNth j (· * ·) (enc x) := by
  funext (k : Fin n)
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    simp only [enc, arr_δ]
    congr 1
    apply arr_congr
    · rw [val_succAbove_succ_castSucc, if_pos (by omega)]; simp
    · rw [val_succAbove_succ_succ, if_pos (by omega)]; simp
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    simp only [enc, arr_δ]
    rw [← mul_inv_rev]
    congr 1
    rw [arr_trans x _ k.succ.castSucc _
      (by rw [Fin.le_def, val_succAbove_succ_castSucc, if_pos (by omega)]; simp)
      (by rw [Fin.le_def, val_succAbove_succ_succ, if_neg (by omega)]; simp)]
    congr 1
    · apply arr_congr
      · simp
      · rw [val_succAbove_succ_succ, if_neg (by omega)]; simp
    · apply arr_congr
      · rw [val_succAbove_succ_castSucc, if_pos (by omega)]; simp
      · simp
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    simp only [enc, arr_δ]
    congr 1
    apply arr_congr
    · rw [val_succAbove_succ_castSucc, if_neg (by omega)]; simp
    · rw [val_succAbove_succ_succ, if_neg (by omega)]; simp

variable (G) in
/-- Nerve chains to inhomogeneous chains, in degree `n`. -/
def chainHom (n : ℕ) : ((nerve (SingleObj G)).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶
      (groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)).X n :=
  Cofan.IsColimit.desc ((nerve (SingleObj G)).isColimitChainComplexXCofan _ n)
    (fun x => ModuleCat.ofHom (Finsupp.lsingle (enc x)))

lemma ι_chainHom {n : ℕ} (x : (nerve (SingleObj G)) _⦋n⦌) :
    (nerve (SingleObj G)).ιChainComplex (R := ModuleCat.of ℤ ℤ) x ≫ chainHom G n =
      ModuleCat.ofHom (Finsupp.lsingle (enc x)) :=
  Cofan.IsColimit.fac _ _ x

lemma chainHom_apply {n : ℕ} (x : (nerve (SingleObj G)) _⦋n⦌) (r : ℤ) :
    (chainHom G n).hom (((nerve (SingleObj G)).ιChainComplex (R := ModuleCat.of ℤ ℤ) x).hom r) =
      Finsupp.single (enc x) r := by
  have := congrArg (fun φ => ModuleCat.Hom.hom φ r) (ι_chainHom (G := G) x)
  simpa using this

variable (G) in
/-- Inhomogeneous chains to nerve chains, in degree `n`. -/
def chainInv (n : ℕ) : (groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)).X n ⟶
    ((nerve (SingleObj G)).chainComplex (ModuleCat.of ℤ ℤ)).X n :=
  ModuleCat.ofHom (Finsupp.lsum ℕ
    (fun g => ((nerve (SingleObj G)).ιChainComplex (R := ModuleCat.of ℤ ℤ) (dec g)).hom))

variable (G) in
/-- Degreewise identification of nerve chains with inhomogeneous chains. -/
def chainIsoX (n : ℕ) :
    ((nerve (SingleObj G)).chainComplex (ModuleCat.of ℤ ℤ)).X n ≅
      (groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)).X n where
  hom := chainHom G n
  inv := chainInv G n
  hom_inv_id := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [Category.comp_id, ← Category.assoc, ι_chainHom]
    ext : 1
    apply LinearMap.ext_ring
    simp only [chainInv, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single, dec_enc]
  inv_hom_id := by
    ext g : 3
    simp only [chainInv, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq]
    rw [chainHom_apply, enc_dec]

lemma chainHom_comm (n : ℕ) :
    chainHom G (n + 1) ≫ (groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)).d (n + 1) n =
      ((nerve (SingleObj G)).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n ≫ chainHom G n := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [reassoc_of% (ι_chainHom x), SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
  simp only [Linear.smul_comp, ι_chainHom]
  ext : 1
  apply LinearMap.ext_ring
  simp [ChainComplex.of_d, Fin.sum_univ_succ, enc_δ_zero, enc_δ_succ]
  erw [groupHomology.inhomogeneousChains.d_single]
  simp [Fin.sum_univ_succ]

variable (G) in
/-- The integral chain complex of the nerve of `SingleObj G` is the complex of
inhomogeneous chains of the trivial representation. -/
def chainIso :
    (nerve (SingleObj G)).chainComplex (ModuleCat.of ℤ ℤ) ≅
      groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ) :=
  HomologicalComplex.Hom.isoOfComponents (chainIsoX G) (by
    rintro i j (rfl : j + 1 = i)
    exact chainHom_comm j)

end NerveGroup

/-- Integral simplicial homology of the nerve of `SingleObj G` is the group homology of `G`
with trivial integral coefficients. -/
def nerveSingleObjHomologyIso (G : Type) [Group G] (q : ℕ) :
    (nerve (SingleObj G)).homology (ModuleCat.of ℤ ℤ) q ≅
      groupHomology (Rep.trivial ℤ G ℤ) q :=
  HomologicalComplex.homologyMapIso (NerveGroup.chainIso G) q

end Submission.Obl.hs304_aspherical_singular_group_homology
