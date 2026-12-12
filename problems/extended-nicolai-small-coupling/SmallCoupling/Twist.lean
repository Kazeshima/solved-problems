import SmallCoupling.Axis

/-! Products of local conjugations, keeping the action on all unselected modes. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

theorem conjugate_star {A a b : Op V} (s : star A = A) (d : A*A = 1) (h : A*a = b*A) :
    A*star a = star b*A := by
  have t := congrArg star h
  rw [star_mul,star_mul,s] at t
  calc
    A*star a = A*(star a*A)*A := by rw [mul_assoc,mul_assoc,d,mul_one]
    _ = star b*A := by rw [t,← mul_assoc,d,one_mul]

theorem conjugate_axis {A a b u v : Op V} (s : star A = A) (d : A*A = 1)
    (h : A*a = u*A) (t : A*b = v*A) :
    A*axis a b = axis u v*A := by
  rw [axis,axis,← mul_assoc,mul_sub,h,conjugate_star s d h,← sub_mul,mul_assoc,
    mul_add,t,conjugate_star s d t,← add_mul,mul_assoc]

namespace Chain

variable {n : ℕ} (L : Chain n V)

def exchanged : Chain n V where
  x := L.h
  h := L.x
  xx := L.hh
  hh := L.xx
  xh := L.hx
  xd := L.hd
  hd := L.xd
  xhd := L.hxd

theorem onsite (i : ZMod n) : PairOK (L.x i) (L.h i) :=
  ⟨L.xx _ _,L.hh _ _,L.xh _ _,L.xac _,L.hac _,L.xhd _ _,L.hxd _ _⟩

abbrev turn (i : ZMod n) := axis (L.x i) (L.h i)

theorem turn_x {i j : ZMod n} (e : i ≠ j) : L.turn i * L.x j = L.x j * L.turn i :=
  axis_off (L.xx _ _) (L.hx _ _) ((L.xd _ _).trans (if_neg e.symm)) (L.xhd _ _)

theorem turn_h {i j : ZMod n} (e : i ≠ j) : L.turn i * L.h j = L.h j * L.turn i :=
  axis_off (L.xh _ _) (L.hh _ _) (L.hxd _ _) ((L.hd _ _).trans (if_neg e.symm))

structure Twist (s : Finset (ZMod n)) (A : Op V) : Prop where
  self : star A = A
  square : A*A = 1
  first : ∀ i ∈ s, A*L.x i = star (L.x i)*A
  second : ∀ i ∈ s, A*L.h i = -star (L.h i)*A
  fix_x : ∀ i ∉ s, A*L.x i = L.x i*A
  fix_h : ∀ i ∉ s, A*L.h i = L.h i*A
  central : ∀ B : Op V, (∀ i ∈ s, B*L.turn i = L.turn i*B) → B*A = A*B

theorem insert_turn {s : Finset (ZMod n)} {A : Op V} (a : L.Twist s A)
    {i : ZMod n} (hi : i ∉ s) : L.Twist (insert i s) (L.turn i * A) := by
  have w := L.onsite i
  have f := a.fix_x i hi
  have t := a.fix_h i hi
  have h : A*L.turn i = L.turn i*A := conjugate_axis a.self a.square f t
  constructor
  · rw [star_mul,a.self,show star (L.turn i) = _ from w.self,h]
  · rw [mul_assoc,← mul_assoc A,h,mul_assoc _ A A,a.square,mul_one,w.square]
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc,f,← mul_assoc,w.first,mul_assoc]
    have e : i ≠ j := by rintro rfl; exact hi hj
    rw [mul_assoc,a.first _ hj,← mul_assoc,conjugate_star w.self w.square (L.turn_x e),mul_assoc]
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc,t,← mul_assoc,w.second,mul_assoc]
    have e : i ≠ j := by rintro rfl; exact hi hj
    rw [mul_assoc,a.second _ hj,← mul_assoc,mul_neg,conjugate_star w.self w.square (L.turn_h e),
      neg_mul,neg_mul,mul_assoc]
  · intro j hj
    obtain ⟨e,q⟩ := (show j ≠ i ∧ j ∉ s by simpa using hj)
    rw [mul_assoc,a.fix_x _ q,← mul_assoc,L.turn_x e.symm,mul_assoc]
  · intro j hj
    obtain ⟨e,q⟩ := (show j ≠ i ∧ j ∉ s by simpa using hj)
    rw [mul_assoc,a.fix_h _ q,← mul_assoc,L.turn_h e.symm,mul_assoc]
  · intro B b
    rw [← mul_assoc,b _ (Finset.mem_insert_self _ _),mul_assoc,
      a.central B (fun j hj => b j (Finset.mem_insert_of_mem hj)),mul_assoc]

theorem twist (s : Finset (ZMod n)) : ∃ A, L.Twist s A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by constructor <;> simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,h⟩ := ih
    exact ⟨_,L.insert_turn h hi⟩

end Chain
end SmallCoupling
