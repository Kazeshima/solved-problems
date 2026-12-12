import SmallCoupling.Character

/-! Equivariant rank-nullity for homogeneous maps of arbitrary nonzero weight. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem lift_along (S : Submodule ℂ V) (f : V →ₗ[ℂ] W) :
    ∃ j : W →ₗ[ℂ] V, (∀ w, j w ∈ S) ∧ (∀ w ∈ S.map f, f (j w) = w) := by
  let a := f.comp S.subtype
  obtain ⟨t,ht⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨b,hb⟩ := t.exists_extend
  refine ⟨S.subtype.comp b,fun w => (b w).property,?_⟩
  intro w hw
  have m : w ∈ LinearMap.range a := by
    unfold a
    rwa [LinearMap.range_comp, range_subtype]
  let x : LinearMap.range a := ⟨w,m⟩
  change a (b w) = w
  rw [show b w = t x from DFunLike.congr_fun hb x]
  exact congrArg Subtype.val (DFunLike.congr_fun ht x)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {G : End ℂ V} {F : End ℂ W} {S : Submodule ℂ V} {f : V →ₗ[ℂ] W} {z : ℂ}

theorem chi_map (s : Keeps G S) (h : ∀ x ∈ S, F (f x) = z • f (G x)) (hz : z ≠ 0) :
    chi F (S.map f) = z * (chi G S - chi G (S ⊓ LinearMap.ker f)) := by
  obtain ⟨j,hj,e⟩ := lift_along S f
  have y : Keeps F (S.map f) := by
    rintro _ ⟨w,hw,rfl⟩
    rw [h w hw]
    exact Submodule.smul_mem _ _ ⟨_,s _ hw,rfl⟩
  have b : Keeps G (S ⊓ LinearMap.ker f) := by
    intro x hx
    have d := h x hx.1
    rw [mem_ker.mp hx.2,map_zero] at d
    exact ⟨s _ hx.1,mem_ker.mpr ((smul_eq_zero.mp d.symm).resolve_left hz)⟩
  have a : Proj (S.map f) (f.comp j) :=
    ⟨fun x => ⟨_,hj x,rfl⟩,e⟩
  have d : Proj (S ⊓ LinearMap.ker f) (proj S - j.comp (f.comp (proj S))) := by
    constructor
    · intro x
      have m := (proj_spec S).1 x
      refine ⟨S.sub_mem m (hj _),mem_ker.mpr ?_⟩
      rw [sub_apply,comp_apply,comp_apply,map_sub,e _ ⟨_,m,rfl⟩,sub_self]
    intro x hx
    rw [sub_apply,comp_apply,comp_apply,(proj_spec S).2 _ hx.1,mem_ker.mp hx.2,
      map_zero,sub_zero]
  have u : F.comp (f.comp j) = z • ((f.comp (proj S)).comp (G.comp j)) := by
    apply LinearMap.ext
    intro x
    simp only [comp_apply,smul_apply]
    rw [h _ (hj x),(proj_spec S).2 _ (s _ (hj _))]
  rw [chi_proj y a,u,map_smul,smul_eq_mul,trace_comp_comm',LinearMap.comp_assoc,
    chi_proj b d,LinearMap.comp_sub,map_sub,chi,sub_sub_cancel]

theorem Homog.chi_map (h : Homog G F f z) (hz : z ≠ 0) (s : Keeps G S) :
    chi F (S.map f) = z * (chi G S - chi G (S ⊓ LinearMap.ker f)) :=
  Graded.chi_map s (fun x _ => h x) hz

theorem Homog.chi_range (h : Homog G F f z) (hz : z ≠ 0) :
    chi F (LinearMap.range f) = z * (trace ℂ V G - chi G (LinearMap.ker f)) := by
  simpa only [Submodule.map_top,top_inf_eq,chi_top] using h.chi_map hz (Keeps.top G)

theorem chi_iso {T : Submodule ℂ W} (s : Keeps G S) (e : V ≃ₗ[ℂ] W)
    (h : ∀ x ∈ S, F (e x) = e (G x)) (d : S.map e.toLinearMap = T) :
    chi G S = chi F T := by
  rw [← d, chi_map s (z := 1) (fun x hx => by simpa using h x hx) one_ne_zero,
    e.ker,inf_bot_eq,chi_bot,sub_zero,one_mul]

end SmallCoupling.Graded
