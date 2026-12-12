import Separation.Matrix

/-!
# A quadratic trace identity

The identity holds for any three integer matrices of size two.
There is no diagonalizability hypothesis or scalar extension.
-/

namespace Hughes.Separation.M

def D (T X Y : M) := tr (T.adj * bracket X T * Y)
def E (T X Y : M) := tr (bracket X T * Y)

theorem D_eq {T : M} (h : det T = 1) (X Y : M) :
    D T X Y = tr (X*T*Y*T.adj) - tr (X*Y) := by
  have hh : T.adj * bracket X T = (T.adj*X*T).sub X := by
    calc
      _ = (T.adj*X*T).sub (T.adj*T*X) := by
        apply ext <;> simp [bracket,sub] <;> ring
      _ = _ := by rw [adj_left h,unit_mul]
  rw [D,hh,tr_swap (X*T*Y),←assoc,←assoc]
  simp [tr,sub]
  ring

set_option maxHeartbeats 6000000 in
theorem quadratic (T X Y : M) :
    det (bracket X T) * det (bracket Y T) =
      D T X Y * D T X Y + T.det * E T X Y * E T X Y - T.tr * D T X Y * E T X Y := by
  simp [D,E,bracket,sub,adj,tr,det]
  ring

theorem D_linear (T X Y : M) (u v : Int) :
    D ((scale u T).sub (scale v 1)) X Y = u*(u*D T X Y - v*E T X Y) := by
  simp [D,E,bracket,sub,scale,adj,tr]
  ring

end Hughes.Separation.M
