import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Constructions
import Mathlib.GroupTheory.OrderOfElement

/-!
# Compact group reductions for Hilbert–Smith

Written by session x0004 on branch `x0004` of o001 (its file
`Submission/Lib/HS304CompactGroups.lean`, commit 228b924), copied here unchanged except
for the namespace, for the glue of o001's split (x0008). These lemmas support the classical
reduction without presupposing Gleason–Yamabe or compact-group duality.
-/

namespace Submission.Obl.hs304_lie_of_no_padic

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- A subgroup containing no nontrivial finite subgroup contains no
nonidentity element of finite order. No commutativity is required. -/
theorem eq_one_of_no_finite_subgroup (K : Subgroup G)
    (hK : ∀ H : Subgroup G, H ≤ K → Finite H → H = ⊥)
    (x : G) (hx : x ∈ K) (hfin : IsOfFinOrder x) : x = 1 := by
  have hcyc := hK (Subgroup.zpowers x) (Subgroup.zpowers_le.mpr hx) hfin.finite_zpowers
  have hx' : x ∈ (⊥ : Subgroup G) := hcyc ▸ Subgroup.mem_zpowers x
  exact hx'

/-- Absence of finite subgroups is hereditary. -/
theorem no_finite_subgroup_of_le {H K : Subgroup G} (hHK : H ≤ K)
    (hK : ∀ L : Subgroup G, L ≤ K → Finite L → L = ⊥) :
    ∀ L : Subgroup G, L ≤ H → Finite L → L = ⊥ := by
  intro L hLH hL
  exact hK L (hLH.trans hHK) hL

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- A nonidentity element of a compact subgroup lies in a nontrivial compact
abelian closed subgroup of it. -/
theorem exists_compact_abelian_subgroup (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (x : G) (hx : x ∈ K) (hx1 : x ≠ 1) :
    ∃ H : Subgroup G, H ≤ K ∧ IsClosed (H : Set G) ∧
      IsCompact (H : Set G) ∧ Nontrivial H ∧ IsMulCommutative H := by
  let H := (Subgroup.zpowers x).topologicalClosure
  have hHK : H ≤ K :=
    (Subgroup.zpowers x).topologicalClosure_minimal (Subgroup.zpowers_le.mpr hx) hK.isClosed
  have hHclosed : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  refine ⟨H, hHK, hHclosed, hK.of_isClosed_subset hHclosed hHK, ?_, inferInstance⟩
  apply (Subgroup.nontrivial_iff_ne_bot H).mpr
  intro hH
  have hxH : x ∈ H := (Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers x)
  exact hx1 (show x ∈ (⊥ : Subgroup G) from hH ▸ hxH)

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
/-- In an abelian subgroup, the absence of finite subgroups gives the
`IsMulTorsionFree` instance used by Mathlib. -/
theorem isMulTorsionFree_of_no_finite_subgroup (H : Subgroup G)
    [IsMulCommutative H]
    (hH : ∀ L : Subgroup G, L ≤ H → Finite L → L = ⊥) :
    IsMulTorsionFree H := by
  apply isMulTorsionFree_iff_not_isOfFinOrder.mpr
  intro a ha hfin
  apply ha
  apply Subtype.ext
  apply eq_one_of_no_finite_subgroup H hH a a.property
  exact (show Function.Injective H.subtype from Subtype.val_injective).isOfFinOrder_iff.mpr hfin

/-- The compact torsion-free structure question can be reduced to compact
abelian subgroups before using any deeper compact-group structure theorem. -/
theorem exists_compact_torsionFree_abelian_subgroup (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (hne : K ≠ ⊥)
    (hfinite : ∀ L : Subgroup G, L ≤ K → Finite L → L = ⊥) :
    ∃ H : Subgroup G, H ≤ K ∧ IsClosed (H : Set G) ∧
      IsCompact (H : Set G) ∧ Nontrivial H ∧
      IsMulCommutative H ∧ IsMulTorsionFree H := by
  obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hxne : x ≠ 1 := fun h => hx1 (Subtype.ext h)
  obtain ⟨H, hHK, hclosed, hcompact, hnontriv, hcomm⟩ :=
    exists_compact_abelian_subgroup K hK x hx hxne
  have := hcomm
  exact ⟨H, hHK, hclosed, hcompact, hnontriv, hcomm,
    isMulTorsionFree_of_no_finite_subgroup H (no_finite_subgroup_of_le hHK hfinite)⟩

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
  [TopologicalSpace G] [T2Space G]

omit [TopologicalSpace G] [T2Space G] in
/-- Evaluation on natural numbers is determined by evaluation at 1. -/
theorem padicHom_natCast (φ : Multiplicative (PadicInt p) →* G) (n : ℕ) :
    φ (Multiplicative.ofAdd (n : PadicInt p)) =
      φ (Multiplicative.ofAdd (1 : PadicInt p)) ^ n := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- The kernel of a continuous homomorphism from the additive p-adic integers
is stable under multiplication by arbitrary p-adic integers. -/
theorem padicHom_mul_mem_ker (φ : Multiplicative (PadicInt p) →* G)
    (hφ : Continuous φ) (a : PadicInt p)
    (ha : φ (Multiplicative.ofAdd a) = 1) (b : PadicInt p) :
    φ (Multiplicative.ofAdd (b * a)) = 1 := by
  have hn : ∀ n : ℕ, φ (Multiplicative.ofAdd ((n : PadicInt p) * a)) = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          ofAdd_add, map_mul, ih, ha, mul_one]
  have heq : (fun b : PadicInt p => φ (Multiplicative.ofAdd (b * a))) =
      fun _ => (1 : G) :=
    PadicInt.denseRange_natCast.equalizer
      (hφ.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))
      continuous_const (funext hn)
  exact congrFun heq b

/-- A nonzero kernel element forces a power of p into the kernel. -/
theorem padicHom_pow_mem_ker (φ : Multiplicative (PadicInt p) →* G)
    (hφ : Continuous φ) (a : PadicInt p) (ha0 : a ≠ 0)
    (ha : φ (Multiplicative.ofAdd a) = 1) :
    φ (Multiplicative.ofAdd ((p : PadicInt p) ^ a.valuation)) = 1 := by
  let u := PadicInt.unitCoeff ha0
  have hid : ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * a =
      (p : PadicInt p) ^ a.valuation := by
    conv_lhs => rw [PadicInt.unitCoeff_spec ha0]
    simp [u, ← mul_assoc]
  simpa only [hid] using padicHom_mul_mem_ker φ hφ a ha (u⁻¹ : (PadicInt p)ˣ)

/-- A continuous p-adic homomorphism with nonidentity generator image is
injective if the target has no nonidentity element of finite order. -/
theorem padicHom_injective_of_torsionFree
    (hG : ∀ x : G, IsOfFinOrder x → x = 1)
    (φ : Multiplicative (PadicInt p) →* G) (hφ : Continuous φ)
    (hφ1 : φ (Multiplicative.ofAdd (1 : PadicInt p)) ≠ 1) :
    Function.Injective φ := by
  apply φ.ker_eq_bot_iff.mp
  apply le_antisymm ?_ bot_le
  intro z hz
  change z = 1
  by_contra hz1
  have hz0 : z.toAdd ≠ (0 : PadicInt p) := by
    intro h
    apply hz1
    exact Multiplicative.toAdd.injective h
  have hpow := padicHom_pow_mem_ker φ hφ z.toAdd hz0 hz
  have hfin : IsOfFinOrder (φ (Multiplicative.ofAdd (1 : PadicInt p))) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨p ^ z.toAdd.valuation, pow_pos (Fact.out : p.Prime).pos _, ?_⟩
    rw [← padicHom_natCast]
    simpa only [Nat.cast_pow] using hpow
  exact hφ1 (hG _ hfin)

/-- A continuous p-adic homomorphism is trivial when it sends 1 to the
identity. -/
theorem padicHom_eq_one_of_generator (φ : Multiplicative (PadicInt p) →* G)
    (hφ : Continuous φ) (hφ1 : φ (Multiplicative.ofAdd (1 : PadicInt p)) = 1) :
    φ = 1 := by
  have heq : (fun a : PadicInt p => φ (Multiplicative.ofAdd a)) = fun _ => (1 : G) :=
    PadicInt.denseRange_natCast.equalizer (hφ.comp continuous_ofAdd) continuous_const
      (funext fun n => by simp [padicHom_natCast, hφ1])
  apply MonoidHom.ext
  intro z
  exact congrFun heq z.toAdd

/-- A nontrivial continuous homomorphism from the p-adic integers into a
group without torsion is a closed embedding. -/
theorem padicHom_isClosedEmbedding_of_ne_one
    (hG : ∀ x : G, IsOfFinOrder x → x = 1)
    (φ : Multiplicative (PadicInt p) →* G) (hφ : Continuous φ) (hne : φ ≠ 1) :
    Topology.IsClosedEmbedding φ := by
  apply hφ.isClosedEmbedding
  apply padicHom_injective_of_torsionFree hG φ hφ
  intro hφ1
  exact hne (padicHom_eq_one_of_generator φ hφ hφ1)

/-- In a group without torsion, excluding p-adic embeddings excludes every
nontrivial continuous homomorphism from the p-adic integers. -/
theorem padicHom_eq_one_of_no_embedding
    (hG : ∀ x : G, IsOfFinOrder x → x = 1)
    (hno : ∀ φ : Multiplicative (PadicInt p) →* G,
      Continuous φ → Function.Injective φ → False)
    (φ : Multiplicative (PadicInt p) →* G) (hφ : Continuous φ) : φ = 1 := by
  by_contra hne
  exact hno φ hφ (padicHom_isClosedEmbedding_of_ne_one hG φ hφ hne).injective

/-- It suffices to construct a nontrivial p-adic homomorphism into each
nontrivial compact abelian torsion-free subgroup. Injectivity and reduction
from arbitrary compact subgroups are supplied by the preceding lemmas. -/
theorem compact_subgroup_eq_bot_of_abelian_padic_hom
    [IsTopologicalGroup G]
    (hstructure : ∀ H : Subgroup G, IsCompact (H : Set G) → Nontrivial H →
      IsMulCommutative H → IsMulTorsionFree H →
      ∃ (q : ℕ) (hq : q.Prime),
        letI : Fact q.Prime := ⟨hq⟩
        ∃ φ : Multiplicative (PadicInt q) →* H, Continuous φ ∧ φ ≠ 1)
    (hno : ∀ (q : ℕ) [Fact q.Prime] (φ : Multiplicative (PadicInt q) →* G),
      Continuous φ → Function.Injective φ → False)
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (hfinite : ∀ L : Subgroup G, L ≤ K → Finite L → L = ⊥) : K = ⊥ := by
  by_contra hne
  obtain ⟨H, hHK, hclosed, hcompact, hnontriv, hcomm, hfree⟩ :=
    exists_compact_torsionFree_abelian_subgroup K hK hne hfinite
  obtain ⟨q, hq, hmap⟩ := hstructure H hcompact hnontriv hcomm hfree
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨φ, hφ, hφne⟩ := hmap
  have := hfree
  have hraw : ∀ a : H, IsOfFinOrder a → a = 1 := fun a => (isOfFinOrder_iff_eq_one a).mp
  exact hno q (H.subtype.comp φ) (continuous_subtype_val.comp hφ)
    (Subtype.val_injective.comp (padicHom_isClosedEmbedding_of_ne_one hraw φ hφ hφne).injective)

/-- In a locally compact Hausdorff topological group, it suffices to exclude
small compact subgroups: any sufficiently small subgroup has compact closure.
This elementary step uses no Lie-group structure theorem. -/
theorem no_small_subgroups_iff_no_small_compact_subgroups
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    (∃ U ∈ nhds (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) ↔
    (∃ U ∈ nhds (1 : G), ∀ H : Subgroup G,
      IsCompact (H : Set G) → (H : Set G) ⊆ U → H = ⊥) := by
  constructor
  · rintro ⟨U, hU, hsub⟩
    exact ⟨U, hU, fun H _ hHU => hsub H hHU⟩
  · rintro ⟨U, hU, hcompact⟩
    obtain ⟨V, hV, hVU, hVc⟩ := local_compact_nhds hU
    refine ⟨V, hV, fun H hHV => ?_⟩
    have hclosureV : (H.topologicalClosure : Set G) ⊆ V :=
      closure_minimal hHV hVc.isClosed
    have hclosureC : IsCompact (H.topologicalClosure : Set G) :=
      hVc.of_isClosed_subset (Subgroup.isClosed_topologicalClosure H) hclosureV
    have hbot := hcompact H.topologicalClosure hclosureC (hclosureV.trans hVU)
    exact le_antisymm (H.le_topologicalClosure.trans hbot.le) bot_le

/-- The finite-subgroup exclusion supplied by Newman reduces NSS to a
statement about compact subgroups without finite subgroups. -/
theorem no_small_subgroups_of_compact_reduction
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hfinite : ∃ U ∈ nhds (1 : G), ∀ L : Subgroup G,
      Finite L → (L : Set G) ⊆ U → L = ⊥)
    (hcompact : ∀ K : Subgroup G, IsCompact (K : Set G) →
      (∀ L : Subgroup G, L ≤ K → Finite L → L = ⊥) → K = ⊥) :
    ∃ U ∈ nhds (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ := by
  apply no_small_subgroups_iff_no_small_compact_subgroups.mpr
  obtain ⟨U, hU, hfinite⟩ := hfinite
  refine ⟨U, hU, fun K hK hKU => hcompact K hK ?_⟩
  intro L hLK hL
  exact hfinite L hL (fun x hx => hKU (hLK hx))

/-- The group-theoretic Hilbert–Smith reduction to NSS, with the compact
abelian structure theorem isolated as its only structure-theoretic premise. -/
theorem no_small_subgroups_of_abelian_padic_hom
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hstructure : ∀ H : Subgroup G, IsCompact (H : Set G) → Nontrivial H →
      IsMulCommutative H → IsMulTorsionFree H →
      ∃ (q : ℕ) (hq : q.Prime),
        letI : Fact q.Prime := ⟨hq⟩
        ∃ φ : Multiplicative (PadicInt q) →* H, Continuous φ ∧ φ ≠ 1)
    (hfinite : ∃ U ∈ nhds (1 : G), ∀ L : Subgroup G,
      Finite L → (L : Set G) ⊆ U → L = ⊥)
    (hno : ∀ (q : ℕ) [Fact q.Prime] (φ : Multiplicative (PadicInt q) →* G),
      Continuous φ → Function.Injective φ → False) :
    ∃ U ∈ nhds (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ := by
  exact no_small_subgroups_of_compact_reduction hfinite
    (compact_subgroup_eq_bot_of_abelian_padic_hom hstructure hno)

end Submission.Obl.hs304_lie_of_no_padic
