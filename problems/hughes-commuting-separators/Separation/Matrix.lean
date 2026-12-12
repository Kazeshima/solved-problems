import Mathlib.Tactic.Ring

/-!
# Integer matrices of size two

Only the four scalar entries are needed. The adjugate implements
inversion on determinant-one matrices.
-/

namespace Hughes.Separation

structure M where
  a : Int
  b : Int
  c : Int
  d : Int

namespace M
variable {X Y Z : M}

theorem ext {X Y : M} (ha : X.a=Y.a) (hb : X.b=Y.b) (hc : X.c=Y.c) (hd : X.d=Y.d) :
    X = Y := by cases X; cases Y; simp_all

instance : One M := ⟨⟨1,0,0,1⟩⟩
instance : Mul M := ⟨fun X Y =>
  ⟨X.a*Y.a+X.b*Y.c,X.a*Y.b+X.b*Y.d,X.c*Y.a+X.d*Y.c,X.c*Y.b+X.d*Y.d⟩⟩

def adj (X : M) : M := ⟨X.d,-X.b,-X.c,X.a⟩
def det (X : M) : Int := X.a*X.d - X.b*X.c
def tr (X : M) : Int := X.a+X.d
def sub (X Y : M) : M := ⟨X.a-Y.a,X.b-Y.b,X.c-Y.c,X.d-Y.d⟩
def scale (s : Int) (X : M) : M := ⟨s*X.a,s*X.b,s*X.c,s*X.d⟩
def bracket (X Y : M) : M := (X*Y).sub (Y*X)

@[simp] theorem mul_a (X Y : M) : (X*Y).a = X.a*Y.a+X.b*Y.c := rfl
@[simp] theorem mul_b (X Y : M) : (X*Y).b = X.a*Y.b+X.b*Y.d := rfl
@[simp] theorem mul_c (X Y : M) : (X*Y).c = X.c*Y.a+X.d*Y.c := rfl
@[simp] theorem mul_d (X Y : M) : (X*Y).d = X.c*Y.b+X.d*Y.d := rfl
@[simp] theorem one_a : (1:M).a=1 := rfl
@[simp] theorem one_b : (1:M).b=0 := rfl
@[simp] theorem one_c : (1:M).c=0 := rfl
@[simp] theorem one_d : (1:M).d=1 := rfl

@[simp] theorem mul_unit (X : M) : X*1=X := by apply ext <;> simp
@[simp] theorem unit_mul (X : M) : 1*X=X := by apply ext <;> simp
@[simp] theorem det_unit : det 1=1 := rfl
theorem assoc (X Y Z : M) : X*Y*Z=X*(Y*Z) := by
  apply ext <;> simp <;> ring

theorem det_mul (X Y : M) : det (X*Y) = det X * det Y := by simp [det]; ring
theorem adj_mul (X Y : M) : adj (X*Y) = adj Y * adj X := by
  apply ext <;> simp [adj] <;> ring
theorem tr_swap (X Y : M) : tr (X*Y) = tr (Y*X) := by simp [tr]; ring

theorem adj_left (h : X.det=1) : X.adj*X=1 := by
  calc
    _ = scale X.det 1 := by apply ext <;> simp [adj,scale,det] <;> ring
    _ = 1 := by rw [h]; apply ext <;> simp [scale]

theorem adj_right (h : X.det=1) : X*X.adj=1 := by
  calc
    _ = scale X.det 1 := by apply ext <;> simp [adj,scale,det] <;> ring
    _ = 1 := by rw [h]; apply ext <;> simp [scale]

theorem cancel (hx : X.det=1) (h : X*Y=X*Z) : Y=Z := by
  have he := congrArg (X.adj * ·) h
  simpa only [←assoc,adj_left hx,unit_mul] using he

theorem tr_conj (hx : X.det=1) (Y : M) : tr (X*Y*X.adj) = tr Y := by
  rw [tr_swap,←assoc,adj_left hx,unit_mul]

end M
end Hughes.Separation
