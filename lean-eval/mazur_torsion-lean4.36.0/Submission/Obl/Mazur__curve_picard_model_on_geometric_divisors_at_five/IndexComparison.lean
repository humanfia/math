import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
import Mathlib.Algebra.Module.LinearMap.Index
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
open LinearMap
noncomputable section
variable {k V W X Y : Type*} [Field k]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y]
  [Module k V] [Module k W] [Module k X] [Module k Y]
structure IndexData (f : V →ₗ[k] W) (i : ℤ) : Prop where
  kernel : Module.Finite k f.ker
  cokernel : Module.Finite k (W ⧸ f.range)
  value : f.index = i
theorem FiniteModel.indexData {f : V →ₗ[k] W} (h : FiniteModel f) : IndexData f f.index := by
  obtain ⟨n,a,s,hs,hK,hP⟩ := h.augmentation
  let l : f.ker →ₗ[k] (f.coprod a).ker := ((LinearMap.inl k V _).comp f.ker.subtype).codRestrict _
    (fun x => by change f x.val + a 0 = 0; rw [map_zero,add_zero,mem_ker.mp x.prop])
  exact ⟨Module.Finite.of_injective l (fun x y he => Subtype.ext (congrArg (fun z : (f.coprod a).ker => z.val.1) he)),
    h.cokernel_finite,rfl⟩
theorem indexData_of_injective {f : V →ₗ[k] W} (hf : Function.Injective f)
    [Module.Finite k (W ⧸ f.range)] : IndexData f (-(Module.finrank k (W ⧸ f.range) : ℤ)) :=
  ⟨by rw [ker_eq_bot.mpr hf]; infer_instance,inferInstance,index_of_injective hf⟩
theorem indexData_equiv (e : V ≃ₗ[k] W) : IndexData e.toLinearMap 0 :=
  ⟨by rw [e.ker]; infer_instance,by rw [e.range]; infer_instance,e.index_eq_zero⟩
theorem IndexData.comp {f : V →ₗ[k] W} {g : W →ₗ[k] X} {a b : ℤ}
    (hg : IndexData g b) (hf : IndexData f a) : IndexData (g.comp f) (b+a) := by
  obtain ⟨hA,hB,ha⟩ := hg
  obtain ⟨hC,hD,hb⟩ := hf
  exact ⟨by rw [ker_comp]; infer_instance,by rw [range_comp]; infer_instance,
    (index_comp g f).trans (congrArg₂ (· + ·) ha hb)⟩
theorem IndexData.prodMap {f : V →ₗ[k] W} {g : X →ₗ[k] Y} {a b : ℤ}
    (hf : IndexData f a) (hg : IndexData g b) : IndexData (f.prodMap g) (a+b) := by
  obtain ⟨hA,hB,ha⟩ := hf
  obtain ⟨hC,hD,hb⟩ := hg
  let q := f.range.mkQ.prodMap g.range.mkQ
  have hq : Function.Surjective q := Function.Surjective.prodMap f.range.mkQ_surjective g.range.mkQ_surjective
  have hr : (f.prodMap g).range = q.ker := by simp [q,ker_prodMap,range_prodMap]
  let c := (Submodule.quotEquivOfEq _ _ hr).trans (q.quotKerEquivOfSurjective hq)
  let l := (LinearEquiv.ofEq _ _ (ker_prodMap f g)).trans (Submodule.prodEquiv _ _)
  refine ⟨Module.Finite.equiv l.symm,Module.Finite.equiv c.symm,?_⟩
  rw [index_eq_finrank_sub,l.finrank_eq,c.finrank_eq,Module.finrank_prod,Module.finrank_prod]
  rw [index_eq_finrank_sub] at ha hb
  omega
theorem index_square {f : V →ₗ[k] W} {g : X →ₗ[k] Y} {u : V →ₗ[k] X} {v : W →ₗ[k] Y}
    {a b c d : ℤ} (hf : IndexData f a) (hg : IndexData g b)
    (hu : IndexData u c) (hv : IndexData v d) (h : g.comp u = v.comp f) : a = b+c-d := by
  have h1 := (hg.comp hu).value
  have h2 := (hv.comp hf).value
  rw [h] at h1
  omega
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
