import Mathlib

namespace Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary

open Set Function
open scoped unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- A path with identified endpoints, with the compact-open topology. -/
abbrev FreeLoop (X : Type*) [TopologicalSpace X] := {f : C(I, X) // f 0 = f 1}

def forgetBase {x : X} : C(Path x x, FreeLoop X) where
  toFun p := ⟨p.toContinuousMap, p.source.trans p.target.symm⟩
  continuous_toFun := continuous_induced_dom.subtype_mk _

abbrev constLoop (x : X) : FreeLoop X := forgetBase (Path.refl x)

def asBased (f : FreeLoop X) : Path (f.val 0) (f.val 0) :=
  ⟨f.val, rfl, f.property.symm⟩

theorem joined_path_iff {p q : Path x y} : Joined p q ↔ p.Homotopic q := by
  constructor
  · rintro ⟨h⟩
    exact ⟨{ toFun := fun z => h z.1 z.2
             continuous_toFun := by fun_prop
             map_zero_left := by simp
             map_one_left := by simp
             prop' := by rintro t s (rfl | hs) <;> simp_all }⟩
  · rintro ⟨h⟩
    exact ⟨{ toFun := h.eval
             continuous_toFun := Path.continuous_uncurry_iff.mp h.continuous
             source' := h.eval_zero
             target' := h.eval_one }⟩

theorem pathConnectedFree [SimplyConnectedSpace X] : PathConnectedSpace (FreeLoop X) := by
  have hf (f : FreeLoop X) : Joined f (constLoop (f.val 0)) :=
    (joined_path_iff.mpr (SimplyConnectedSpace.paths_homotopic (asBased f)
      (Path.refl (f.val 0)))).map forgetBase.continuous
  have hc : Continuous (constLoop : X → FreeLoop X) := by
    apply Continuous.subtype_mk
    exact ContinuousMap.continuous_const'
  exact ⟨⟨constLoop (Classical.arbitrary X)⟩, fun f g =>
    ((hf f).trans ((PathConnectedSpace.joined _ _).map hc)).trans (hf g).symm⟩

/-- Slide the starting point of a loop back along a path to the chosen base. -/
theorem freely_based [PathConnectedSpace X] (f : FreeLoop X) (e : X) :
    ∃ q : Path e e, Joined f (forgetBase q) := by
  let p := asBased f
  let k := PathConnectedSpace.somePath (f.val 0) e
  let w (t : I) : Path (f.val 0) (k t) :=
    ⟨⟨fun u => k (t * u), by fun_prop⟩, by simp [k], by simp⟩
  let loops (t : I) := ((w t).symm.trans p).trans (w t)
  have hw : Continuous ↿w := by change Continuous (fun z : I × I => k (z.1 * z.2)); fun_prop
  have hc : Continuous (fun t => forgetBase (loops t)) := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous ↿loops
    exact Path.trans_continuous_family (fun t => (w t).symm.trans p)
      (Path.trans_continuous_family (fun t => (w t).symm) (Path.symm_continuous_family w hw)
        (fun _ : I => p) (p.continuous.comp continuous_snd)) w hw
  refine ⟨(loops 1).cast k.target.symm k.target.symm, ?_⟩
  refine Joined.trans (y := forgetBase (loops 0)) ?_ ⟨⟨⟨_, hc⟩, rfl, rfl⟩⟩
  let r := (Path.refl (f.val 0)).trans p
  have eq₀ : forgetBase (loops 0) = forgetBase (r.trans (Path.refl (f.val 0))) := by
    ext u
    change (((w 0).symm.trans p).trans (w 0)) u = (r.trans (Path.refl _)) u
    simp only [Function.comp_apply, r, Path.trans_apply, Path.symm_apply, w, Path.coe_mk_mk, zero_mul,
      k.source, Path.refl_apply]
  rw [eq₀]
  exact (joined_path_iff.mpr ((Path.Homotopic.refl_trans p).symm.trans
    (Path.Homotopic.trans_refl r).symm)).map forgetBase.continuous

/-- Swap the two interval coordinates. The fixed ends become based-loop conditions. -/
def transpose {x : X} (p : Path (constLoop x) (constLoop x)) : FreeLoop (Path x x) :=
  ⟨⟨fun s => ⟨⟨fun t => (p t).val s, by fun_prop⟩,
      congrArg (fun q : FreeLoop X => q.val s) p.source,
      congrArg (fun q : FreeLoop X => q.val s) p.target⟩,
    Path.continuous_uncurry_iff.mp (by change Continuous (fun z : I × I => (p z.2).val z.1); fun_prop)⟩,
    Path.ext (funext fun t => (p t).property)⟩

def untranspose {x : X} (f : FreeLoop (Path x x)) : Path (constLoop x) (constLoop x) where
  toFun t := ⟨⟨fun s => f.val s t, by fun_prop⟩, congrArg (fun p : Path x x => p t) f.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : I × I => f.val z.2 z.1)
    fun_prop
  source' := Subtype.ext (ContinuousMap.ext fun _ => Path.source _)
  target' := Subtype.ext (ContinuousMap.ext fun _ => Path.target _)

theorem continuous_untranspose {x : X} : Continuous (@untranspose X _ x) := by
  apply Path.continuous_uncurry_iff.mp
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (FreeLoop (Path x x) × I) × I => z.1.1.val z.2 z.1.2)
  fun_prop

private def swapBased {x : X} (p : Path (Path.refl x) (Path.refl x)) :
    Path (Path.refl x) (Path.refl x) where
  toFun s := ⟨⟨fun t => p t s, by fun_prop⟩, by simp, by simp⟩
  continuous_toFun := Path.continuous_uncurry_iff.mp (by change Continuous (fun z : I × I => p z.2 z.1); fun_prop)
  source' := Path.ext (funext fun _ => Path.source _)
  target' := Path.ext (funext fun _ => Path.target _)

/-- Every based loop of free loops comes, up to homotopy, from a loop of based loops. -/
theorem lift_free_loop [SimplyConnectedSpace X] {x : X} (p : Path (constLoop x) (constLoop x)) :
    ∃ q : Path (Path.refl x) (Path.refl x), p.Homotopic (q.map forgetBase.continuous) := by
  let : PathConnectedSpace (Path x x) :=
    ⟨⟨Path.refl x⟩, fun a b => joined_path_iff.mpr (SimplyConnectedSpace.paths_homotopic a b)⟩
  obtain ⟨q,h⟩ := freely_based (transpose p) (Path.refl x)
  exact ⟨swapBased q, joined_path_iff.mp (h.map continuous_untranspose)⟩

/-- The two paths around a product square give the Eckmann–Hilton commutation
in the fundamental group of an H-space. -/
theorem hspace_loops_comm {Z : Type*} [TopologicalSpace Z] [HSpace Z]
    (p q : Path (HSpace.e : Z) HSpace.e) : (p.trans q).Homotopic (q.trans p) := by
  let e : Z := HSpace.e
  let r := Path.refl e
  let m : C(Z × Z, Z) := HSpace.hmul
  have he : m (e,e) = e := HSpace.hmul_e_e
  have hr (v : Path e e) : ((v.prod r).map m.continuous).Homotopic (v.cast he he) := by
    refine ⟨{ toFun := fun z => HSpace.hmulE (z.1, v z.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun s => HSpace.hmulE.apply_zero (v s)
              map_one_left := fun s => HSpace.hmulE.apply_one (v s)
              prop' := ?_ }⟩
    rintro t s (hs | hs) <;> obtain rfl := hs <;>
      exact HSpace.hmulE.eq_fst t (by first | exact v.source | exact v.target)
  have hl (v : Path e e) : ((r.prod v).map m.continuous).Homotopic (v.cast he he) := by
    refine ⟨{ toFun := fun z => HSpace.eHmul (z.1, v z.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun s => HSpace.eHmul.apply_zero (v s)
              map_one_left := fun s => HSpace.eHmul.apply_one (v s)
              prop' := ?_ }⟩
    rintro t s (hs | hs) <;> obtain rfl := hs <;>
      exact HSpace.eHmul.eq_fst t (by first | exact v.source | exact v.target)
  have square : ((p.prod r).trans (r.prod q)).Homotopic ((r.prod q).trans (p.prod r)) := by
    rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
    exact Nonempty.map2 Path.Homotopic.prodHomotopy
      ((Path.Homotopic.trans_refl p).trans (Path.Homotopic.refl_trans p).symm)
      ((Path.Homotopic.refl_trans q).trans (Path.Homotopic.trans_refl q).symm)
  have hm := square.map m
  rw [Path.map_trans, Path.map_trans] at hm
  exact (((hr p).hcomp (hl q)).symm.trans (hm.trans ((hl q).hcomp (hr p)))).pathCast he.symm he.symm

theorem free_loops_comm [SimplyConnectedSpace X] (x : X)
    (a b : FundamentalGroup (FreeLoop X) (constLoop x)) : a * b = b * a := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep a.asHom
  obtain ⟨q, hq⟩ := Quotient.exists_rep b.asHom
  obtain ⟨p', Hp⟩ := lift_free_loop p
  obtain ⟨q', Hq⟩ := lift_free_loop q
  have h := (hspace_loops_comm p' q').map forgetBase
  rw [Path.map_trans, Path.map_trans] at h
  have hpq := (Hp.hcomp Hq).trans (h.trans (Hq.hcomp Hp).symm)
  apply CategoryTheory.End.ext
  change b.asHom.trans a.asHom = a.asHom.trans b.asHom
  rw [← hp, ← hq]
  exact Quotient.sound hpq.symm

end
end Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary
