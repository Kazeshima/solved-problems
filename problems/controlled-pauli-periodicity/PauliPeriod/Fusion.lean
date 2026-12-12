import PauliPeriod.Certificates
import PauliPeriod.Shear

/-! Pairing independent monomial systems preserves level bounds.
The two factors need not be isomorphic. -/

namespace PauliPeriod

variable {V W ι κ : Type}

def joinPerm (p : Equiv.Perm V) (q : Equiv.Perm W) : Equiv.Perm (V × W) :=
  Equiv.prodCongr p q

theorem join_apply (p : Equiv.Perm V) (q : Equiv.Perm W) (x : V × W) :
    joinPerm p q x = (p x.1,q x.2) := rfl

theorem join_one : joinPerm (1 : Equiv.Perm V) (1 : Equiv.Perm W) = 1 := rfl

theorem join_mul (p p' : Equiv.Perm V) (q q' : Equiv.Perm W) :
    joinPerm p q * joinPerm p' q' = joinPerm (p*p') (q*q') := rfl

theorem join_pow (p : Equiv.Perm V) (q : Equiv.Perm W) (t : ℕ) :
    joinPerm p q ^ t = joinPerm (p^t) (q^t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ,ih,join_mul,pow_succ,pow_succ]

def fuse (a : Mon V) (b : Mon W) : Mon (V × W) :=
  ⟨joinPerm a.p b.p,fun x => a.s x.1 + b.s x.2⟩

theorem fuse_mul (a c : Mon V) (b d : Mon W) :
    fuse a b * fuse c d = fuse (a*c) (b*d) := by
  refine Mon.ext rfl ?_
  funext x
  exact add_add_add_comm _ _ _ _

theorem fuse_inv (a : Mon V) (b : Mon W) :
    (fuse a b)⁻¹ = fuse a⁻¹ b⁻¹ := by
  refine Mon.ext rfl ?_
  funext x
  exact neg_add _ _

theorem fuse_pure (p : Equiv.Perm V) (q : Equiv.Perm W) :
    fuse (Mon.pure p) (Mon.pure q) = Mon.pure (joinPerm p q) :=
  Mon.ext rfl (funext fun _ => zero_add _)

variable [AddCommGroup V] [AddCommGroup W]

theorem fuse_mem {a : Mon V} {b : Mon W} (h : a ∈ pauli V) (g : b ∈ pauli W) :
    fuse a b ∈ pauli (V × W) := by
  obtain ⟨⟨v,hv⟩,s⟩ := h
  obtain ⟨⟨w,hw⟩,r⟩ := g
  refine ⟨⟨(v,w),fun x => ?_⟩,(s.comp aff_id.fst).add (r.comp aff_id.snd)⟩
  exact Prod.ext (hv _) (hw _)

variable [Module Bit V] [Module Bit W]

theorem pauli_split {p : Mon (V × W)} (h : p ∈ pauli (V × W)) :
    ∃ a ∈ pauli V, ∃ b ∈ pauli W, p = fuse a b := by
  obtain ⟨⟨⟨v,w⟩,hv⟩,s⟩ := h
  have t : Aff (fun y : W => p.s (0,y) - p.s 0) := by
    intro z x y
    simp only [inc,sub_sub_sub_cancel_right]
    simpa [inc] using s (0,z) (0,x) (0,y)
  refine ⟨⟨translate v,fun x => p.s (x,0)⟩,
    ⟨⟨v,fun _ => rfl⟩,s.comp (aff_id.pair (aff_const _))⟩,
    ⟨translate w,fun y => p.s (0,y)-p.s 0⟩,⟨⟨w,fun _ => rfl⟩,t⟩,?_⟩
  apply Mon.ext
  · exact Equiv.ext hv
  · funext ⟨x,y⟩
    simpa [inc,fuse] using s.step (x,0) (0,y)

theorem Stage.fuse {k : ℕ} {a : Mon V} {b : Mon W}
    (h : Stage (pauli _) k a) (e : Stage (pauli _) k b) :
    Stage (pauli _) k (fuse a b) := by
  induction k generalizing a b with
  | zero => exact fuse_mem h e
  | succ k ih =>
    rw [stage_succ] at h e ⊢
    intro p hp
    obtain ⟨c,hc,d,hd,rfl⟩ := pauli_split hp
    rw [fuse_mul,fuse_inv,fuse_mul]
    exact ih (h c hc) (e d hd)

omit [Module Bit V] in
theorem pure_clifford {p : Equiv.Perm V} (h : Aff (fun x => p x)) :
    Stage (pauli _) 1 (Mon.pure p) := mon_clifford h (aff_const _).toQuad

theorem exact_join {p : Equiv.Perm V} {q : Equiv.Perm W}
    (h : ExactLevel (pauli _) 3 (Mon.pure p))
    (e : Stage (pauli _) 2 (Mon.pure q)) :
    ExactLevel (pauli _) 3 (Mon.pure (joinPerm p q)) := by
  simp only [ExactLevel,level_succ] at h ⊢
  refine ⟨by rw [← fuse_pure]; exact h.1.fuse e,fun t => h.2 ?_⟩
  exact pure_clifford ((aff_of_clifford t).fst.comp (aff_id.pair (aff_const (0 : W))))

end PauliPeriod
