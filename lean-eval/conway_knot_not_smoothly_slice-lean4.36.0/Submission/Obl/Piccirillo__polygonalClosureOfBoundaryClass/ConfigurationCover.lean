-- Adapted from o004 x0003, 7507224.
import Submission.Lib.DiskMeridians

open Set Function Filter TopologicalSpace
open scoped Topology

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Lib.DiskMeridians

namespace ConfPoints

abbrev Marked (n : ℕ) := {p : Conf n × ℂ // p.2 ∈ (p.1.val : Set ℂ)}

def forget {n : ℕ} (p : Marked n) : Conf n := p.val.1

def coord {n : ℕ} (p : Marked n) : ℂ := p.val.2

theorem continuous_forget {n : ℕ} : Continuous (@forget n) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_coord {n : ℕ} : Continuous (@coord n) :=
  continuous_snd.comp continuous_subtype_val

theorem finite_points {n : ℕ} (K : Conf n) : (K.val : Set ℂ).Finite :=
  finite_coe_iff.mp (Finite.of_equiv (Fin n) K.property.some)

private def hits {n : ℕ} (V : Set ℂ) := {L : Conf n | ((L.val : Set ℂ) ∩ V).Nonempty}

private theorem open_hits {n : ℕ} {V : Set ℂ} (h : IsOpen V) : IsOpen (hits (n := n) V) :=
  (Compacts.isOpen_inter_nonempty_of_isOpen h).preimage continuous_subtype_val

private theorem rectangle {n : ℕ} {S : Set (Marked n)} (ho : IsOpen S)
    (p : Marked n) (hp : p ∈ S) :
    ∃ U : Set (Conf n), ∃ V : Set ℂ, IsOpen U ∧ IsOpen V ∧ forget p ∈ U ∧ coord p ∈ V ∧
      ∀ q : Marked n, forget q ∈ U → coord q ∈ V → q ∈ S := by
  obtain ⟨W,ow,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨U,V,ou,ov,hU,hV,sub⟩ := isOpen_prod_iff.mp ow (forget p) (coord p) hp
  exact ⟨U,V,ou,ov,hU,hV,fun _ hu hv => sub ⟨hu,hv⟩⟩

theorem forget_open {n : ℕ} : IsOpenMap (@forget n) := by
  intro S ho
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨U,V,ou,ov,hU,hV,sub⟩ := rectangle ho p hp
  apply mem_of_superset ((ou.inter (open_hits ov)).mem_nhds
    (show forget p ∈ U ∩ hits V from ⟨hU,coord p,p.property,hV⟩))
  rintro L ⟨hL,y,hy,hv⟩
  exact ⟨⟨(L,y),hy⟩,sub _ hL hv,rfl⟩

theorem forget_closed {n : ℕ} : IsClosedMap (@forget n) := by
  classical
  intro S hc
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro K hK
  let I := (K.val : Set ℂ)
  let _ : Finite I := (finite_points K).to_subtype
  have loc (w : I) := rectangle hc.isOpen_compl (⟨(K,w.val),w.property⟩ : Marked n)
    (fun h => hK ⟨_,h,rfl⟩)
  choose U V ou ov hU hV sub using loc
  let W := {L : Conf n | (L.val : Set ℂ) ⊆ ⋃ w, V w}
  have ow : IsOpen W :=
    (Compacts.isOpen_subsets_of_isOpen (isOpen_iUnion ov)).preimage continuous_subtype_val
  have ok : K ∈ W := fun x hx => mem_iUnion_of_mem (⟨x,hx⟩ : I) (hV _)
  apply mem_of_superset (((isOpen_iInter_of_finite ou).inter ow).mem_nhds
    (show K ∈ (⋂ w, U w) ∩ W from ⟨mem_iInter.mpr hU,ok⟩))
  rintro L ⟨hL,hw⟩ ⟨p,hp,rfl⟩
  obtain ⟨w,hv⟩ := mem_iUnion.mp (hw p.property)
  exact sub w p (mem_iInter.mp hL w) hv hp

private theorem one_per_piece {n : ℕ} {K L : Conf n} (V : ℂ → Set ℂ)
    (dis : (K.val : Set ℂ).PairwiseDisjoint V) (hit : ∀ i : (K.val : Set ℂ), L ∈ hits (V i))
    (i : (K.val : Set ℂ)) {x y : ℂ} (hx : x ∈ (L.val : Set ℂ)) (hy : y ∈ (L.val : Set ℂ))
    (vx : x ∈ V i) (vy : y ∈ V i) : x = y := by
  classical
  let I := (K.val : Set ℂ)
  let J := (L.val : Set ℂ)
  let _ : Finite I := (finite_points K).to_subtype
  choose v hv using hit
  let g (a : I) : J := ⟨v a,(hv a).1⟩
  have who (a b : I) (h : v a ∈ V b) : a = b :=
    Subtype.ext (dis.elim a.property b.property (fun d => disjoint_left.mp d (hv a).2 h))
  have ig : Injective g := by
    intro a b h
    apply who a b
    rw [show v a = v b from congrArg Subtype.val h]
    exact (hv b).2
  let e : J ≃ I := L.property.some.symm.trans K.property.some
  have sg : Surjective g := by
    intro z
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective (e.injective.comp ig) (e z)
    exact ⟨a,e.injective ha⟩
  obtain ⟨a,ha⟩ := sg ⟨x,hx⟩
  obtain ⟨b,hb⟩ := sg ⟨y,hy⟩
  have ea : v a = x := congrArg Subtype.val ha
  have eb : v b = y := congrArg Subtype.val hb
  have ai := who a i (ea ▸ vx)
  have bi := who b i (eb ▸ vy)
  exact ea.symm.trans ((congrArg v (ai.trans bi.symm)).trans eb)

private theorem fiber_finite {n : ℕ} (K : Conf n) : ((@forget n) ⁻¹' {K}).Finite := by
  let f (w : (K.val : Set ℂ)) : Marked n := ⟨(K,w.val),w.property⟩
  let _ := (finite_points K).to_subtype
  apply (finite_range f).subset
  rintro ⟨⟨L,w⟩,hw⟩ he
  obtain rfl : L = K := he
  exact ⟨⟨w,hw⟩,rfl⟩

/-- The universal marking of one point in an unordered plane configuration
is a covering. Local sheets select the unique point in each disjoint open
neighborhood of the marked configuration. -/
theorem covering {n : ℕ} : IsCoveringMap (@forget n) := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply forget_closed.isCoveringMapOn_of_isLocalHomeomorphOn (fun K _ => fiber_finite K)
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro p _
  let K := forget p
  let I := (K.val : Set ℂ)
  let _ : Finite I := (finite_points K).to_subtype
  obtain ⟨V,hV,dis⟩ := (finite_points K).t2_separation
  let O : Set (Conf n) := ⋂ i : I, hits (V i)
  have oo : IsOpen O := isOpen_iInter_of_finite fun i : I => open_hits (hV i).2
  let U := forget ⁻¹' O ∩ coord ⁻¹' V (coord p)
  have ou : IsOpen U := (oo.preimage continuous_forget).inter ((hV _).2.preimage continuous_coord)
  have hp : p ∈ U := ⟨mem_iInter.mpr fun i => ⟨i.val,i.property,(hV i).1⟩,(hV _).1⟩
  refine ⟨U,ou.mem_nhds hp,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_forget.comp continuous_subtype_val) ?_ (forget_open.comp ou.isOpenMap_subtype_val)⟩
  rintro ⟨⟨⟨L,x⟩,hx⟩,hu⟩ ⟨⟨⟨M,y⟩,hy⟩,hv⟩ he
  obtain rfl : L = M := he
  have xy : x = y := one_per_piece V dis (mem_iInter.mp hu.1) ⟨coord p,p.property⟩ hx hy hu.2 hv.2
  subst y
  rfl

end ConfPoints

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
