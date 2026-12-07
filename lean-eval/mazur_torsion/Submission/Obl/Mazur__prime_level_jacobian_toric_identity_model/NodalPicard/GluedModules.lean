import Mathlib.RingTheory.PicardGroup
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
noncomputable section
variable {S T D : Type*} [CommRing S] [CommRing T] [CommRing D]
variable (f : S →+* D) (g : T →+* D)
/-- Coordinate ring of the two components with matching restrictions. -/
def gluedPair : Subring (S × T) where
  carrier := {x | f x.1 = g x.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by change f (x.1+y.1) = g (x.2+y.2); rw [map_add,map_add,hx,hy]
  mul_mem' {x y} hx hy := by change f (x.1*y.1) = g (x.2*y.2); rw [map_mul,map_mul,hx,hy]
  neg_mem' {x} hx := by change f (-x.1) = g (-x.2); rw [map_neg,map_neg,hx]
/-- Trivial rank-one modules on both components, with transition unit u. -/
def frameModule (u : Dˣ) : Submodule (gluedPair f g) (S × T) where
  carrier := {x | g x.2 = (u:D)*f x.1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by change g (x.2+y.2) = u * f (x.1+y.1); rw [map_add,map_add,mul_add,hx,hy]
  smul_mem' r x hx := by
    change g (r.val.2*x.2) = u*f (r.val.1*x.1)
    rw [map_mul,map_mul,hx,r.property]; ring
private theorem mem_one_pair {x : S × T} : x ∈ (1 : Submodule (gluedPair f g) (S × T)) ↔
    f x.1 = g x.2 := by
  rw [Submodule.mem_one]
  exact ⟨fun ⟨a,h⟩ => h ▸ a.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
theorem frameModule_one : frameModule f g 1 = 1 := by
  ext x
  rw [mem_one_pair]
  change g x.2 = (1:D)*f x.1 ↔ _
  rw [one_mul,eq_comm]
theorem frameModule_mul (hf : Function.Surjective f) (hg : Function.Surjective g)
    (u v : Dˣ) : frameModule f g u * frameModule f g v = frameModule f g (u*v) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    intro x hx y hy
    change g (x.2*y.2) = ((u:D)*v)*f (x.1*y.1)
    rw [map_mul,map_mul,hx,hy]; ring
  rintro ⟨a,b⟩ hab
  change g b = ((u:D)*v)*f a at hab
  obtain ⟨b',hb'⟩ := hg ((u:D)*f a)
  obtain ⟨t,ht⟩ := hg (v:D)
  obtain ⟨s,hs⟩ := hf (↑u⁻¹:D)
  have h₁ : (a,b') ∈ frameModule f g u := hb'
  have h₂ : ((1:S),t) ∈ frameModule f g v := by change g t = v*f 1; rw [ht,map_one,mul_one]
  have h₃ : (s,(1:T)) ∈ frameModule f g u := by change g 1 = u*f s; rw [map_one,hs,Units.mul_inv]
  have h₄ : ((0:S),b-b'*t) ∈ frameModule f g v := by
    change g (b-b'*t) = v*f 0
    rw [map_sub,map_mul,hb',ht,hab,map_zero]; ring
  have H := (frameModule f g u * frameModule f g v).add_mem (Submodule.mul_mem_mul h₁ h₂)
    (Submodule.mul_mem_mul h₃ h₄)
  simpa only [Prod.mk_mul_mk,Prod.mk_add_mk,mul_one,one_mul,mul_zero,add_zero,add_sub_cancel] using H
/-- Units on the common closed subscheme give all invertible submodules
of the componentwise trivial bundle. -/
def frameUnits (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Dˣ →* (Submodule (gluedPair f g) (S × T))ˣ where
  toFun u := Units.mkOfMulEqOne (frameModule f g u) (frameModule f g u⁻¹)
    (by rw [frameModule_mul f g hf hg,mul_inv_cancel,frameModule_one])
  map_one' := Units.ext (frameModule_one f g)
  map_mul' u v := Units.ext (frameModule_mul f g hf hg u v).symm
theorem frameUnits_injective (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Injective (frameUnits f g hf hg) := by
  intro u v h
  have he : frameModule f g u = frameModule f g v := congrArg Units.val h
  obtain ⟨b,hb⟩ := hg (u:D)
  have hm : ((1:S),b) ∈ frameModule f g u := by change g b = u*f 1; rw [hb,map_one,mul_one]
  rw [he] at hm
  change g b = v*f 1 at hm
  exact Units.ext (by simpa only [hb,map_one,mul_one] using hm)
private theorem projection_one (hg : Function.Surjective g)
    (I : (Submodule (gluedPair f g) (S×T))ˣ) : ∃ x ∈ I.val, x.1 = 1 := by
  have H : (1:S×T) ∈ I.val * (I⁻¹).val := by
    rw [I.mul_inv]
    exact (mem_one_pair f g).mpr (by rw [Prod.fst_one,Prod.snd_one,map_one,map_one])
  have all (z : S×T) (hz : z ∈ I.val * (I⁻¹).val) : ∃ x ∈ I.val, x.1 = z.1 := by
    refine Submodule.mul_induction_on hz (fun a ha b _ => ?_) (fun a b ha hb => ?_)
    ·
      obtain ⟨t,ht⟩ := hg (f b.1)
      let r : gluedPair f g := ⟨(b.1,t),ht.symm⟩
      exact ⟨r • a,I.val.smul_mem _ ha,mul_comm ..⟩
    · obtain ⟨m,hm,e⟩ := ha
      obtain ⟨n,hn,e'⟩ := hb
      exact ⟨m+n,I.val.add_mem hm hn,congrArg₂ (·+·) e e'⟩
  exact all 1 H
theorem frameUnits_surjective (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (frameUnits f g hf hg) := by
  intro M
  obtain ⟨a,ha,ha₁⟩ := projection_one f g hg M
  obtain ⟨b,hb,hb₁⟩ := projection_one f g hg M⁻¹
  have pair {x y : S×T} (hx : x ∈ M.val) (hy : y ∈ (M⁻¹).val) :
      f x.1*f y.1 = g x.2*g y.2 := by
    have h := Submodule.mul_mem_mul hx hy
    rw [M.mul_inv] at h
    simpa only [Prod.fst_mul,Prod.snd_mul,map_mul] using (mem_one_pair f g).mp h
  have hab : g a.2*g b.2 = 1 := by simpa only [ha₁,hb₁,map_one,mul_one] using (pair ha hb).symm
  let u := Units.mkOfMulEqOne (g a.2) (g b.2) hab
  have hM : M.val ≤ frameModule f g u := by
    intro x hx
    have h := pair hx hb
    rw [hb₁,map_one,mul_one] at h
    change g x.2 = g a.2*f x.1
    rw [h,mul_left_comm,hab,mul_one]
  have hN : (M⁻¹).val ≤ frameModule f g u⁻¹ := by
    intro y hy
    have h := pair ha hy
    rw [ha₁,map_one,one_mul] at h
    change g y.2 = g b.2*f y.1
    rw [h,← mul_assoc,mul_comm (g b.2),hab,one_mul]
  refine ⟨u,Units.ext (le_antisymm ?_ hM)⟩
  change frameModule f g u ≤ M.val
  calc
    _ = frameModule f g u * ((M⁻¹).val*M.val) := by rw [M.inv_mul,mul_one]
    _ = (frameModule f g u * (M⁻¹).val)*M.val := (mul_assoc ..).symm
    _ ≤ (frameModule f g u * frameModule f g u⁻¹)*M.val :=
      by gcongr
    _ = M.val := by rw [frameModule_mul f g hf hg,mul_inv_cancel,frameModule_one,one_mul]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
