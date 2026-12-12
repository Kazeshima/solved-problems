import TraceSchur.Basic

/-! # A four-letter free algebra for exact operator identities -/

open Matrix TraceSchur
open scoped Matrix ComplexOrder

namespace UnitalOrders
/-- A coefficient at a word is stored along the path through its letters. -/
inductive Free where
  | nil
  | node (val : ℤ) (a b x y : Free)

namespace Free

def plus : Free → Free → Free
  | nil, q => q
  | q, nil => q
  | node s l m p q, node t a b x y => node (s+t) (plus l a) (plus m b) (plus p x) (plus q y)

def scale (k : ℤ) : Free → Free
  | nil => nil
  | node s a b x y => node (k*s) (scale k a) (scale k b) (scale k x) (scale k y)

def times : Free → Free → Free
  | nil, _ => nil
  | node s a b x y, q =>
    plus (scale s q) (node 0 (times a q) (times b q) (times x q) (times y q))

def isZero : Free → Bool
  | nil => true
  | node k a b x y => decide (k = 0) && a.isZero && b.isZero && x.isZero && y.isZero

instance : Add Free := ⟨plus⟩
instance : Mul Free := ⟨times⟩
instance : SMul ℤ Free := ⟨scale⟩
instance : Sub Free := ⟨fun p q => plus p (scale (-1) q)⟩
instance : Zero Free := ⟨nil⟩
instance : One Free := ⟨node 1 nil nil nil nil⟩

def va := node 0 1 nil nil nil
def vb := node 0 nil 1 nil nil
def vx := node 0 nil nil 1 nil
def vy := node 0 nil nil nil 1

structure Inputs (ι : Type*) where
  a : Mat ι
  b : Mat ι
  x : Mat ι
  y : Mat ι

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Inputs ι)

def read : Free → Mat ι
  | nil => 0
  | node s a b x y => s • (1 : Mat ι) + g.a * read a + g.b * read b + g.x * read x + g.y * read y

theorem read_plus (p q : Free) :
    read g (plus p q) = read g p + read g q := by
  induction p generalizing q with
  | nil => simp [plus,read]
  | node s a b x y ia ib ix iy =>
    cases q with
    | nil => simp [plus,read]
    | node =>
      simp only [plus,read,ia,ib,ix,iy,add_smul,mul_add]
      abel

theorem read_scale (k : ℤ) (p : Free) :
    read g (scale k p) = k • read g p := by
  induction p with
  | nil => simp [scale,read]
  | node s a b x y ia ib ix iy =>
    simp only [scale,read,ia,ib,ix,iy,mul_smul_comm,smul_add,MulAction.mul_smul]

theorem read_times (p q : Free) :
    read g (times p q) = read g p * read g q := by
  induction p with
  | nil => simp [times,read]
  | node s a b x y ia ib ix iy =>
    simp only [times,read,read_plus,read_scale,ia,ib,ix,iy,zero_smul,zero_add,add_mul,
      smul_mul_assoc,one_mul,mul_assoc,add_assoc]

@[simp] theorem read_add (p q : Free) : read g (p+q) = read g p + read g q :=
  read_plus g p q
@[simp] theorem read_sub (p q : Free) : read g (p-q) = read g p - read g q := by
  change read g (plus p (scale (-1) q)) = _
  rw [read_plus,read_scale,neg_one_smul,sub_eq_add_neg]
@[simp] theorem read_mul (p q : Free) : read g (p*q) = read g p * read g q :=
  read_times g p q
@[simp] theorem read_smul (k : ℤ) (p : Free) : read g (k • p) = k • read g p :=
  read_scale g k p
@[simp] theorem read_zero : read g 0 = 0 := rfl
@[simp] theorem read_one : read g 1 = 1 := by
  change read g (node 1 nil nil nil nil) = _
  simp [read]

@[simp] theorem read_a : read g va = g.a := by simp [va,read]
@[simp] theorem read_b : read g vb = g.b := by simp [vb,read]
@[simp] theorem read_x : read g vx = g.x := by simp [vx,read]
@[simp] theorem read_y : read g vy = g.y := by simp [vy,read]

theorem sound {p : Free} (h : p.isZero = true) : read g p = 0 := by
  induction p with
  | nil => rfl
  | node s a b x y ia ib ix iy =>
    simp only [isZero,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hs,ha⟩,hb⟩,hx⟩,hy⟩ := h
    simp [read,hs,ia ha,ib hb,ix hx,iy hy]

theorem certified {p q : Free} (h : (p - q).isZero = true) : read g p = read g q := by
  simpa only [read_sub,sub_eq_zero] using sound g h

end
end Free

end UnitalOrders
