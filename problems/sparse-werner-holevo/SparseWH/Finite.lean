import SparseWH.Cyclic

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! Finite matching tables from three group-divisible designs. Each row
    is stored in increasing site order, five bits per entry, low bits first.
    The kernel checks the involution equations, holes, and coverage. -/

namespace Houses

variable {m d : ℕ}

abbrev Small (m d : ℕ) := Site (Fin m) (Fin d)

def number : Small m d → ℕ
  | .inl (i,a,b) => 4*i.val + 2*a.toNat + b.toNat
  | .inr (j,z) => 4*m + 2*j.val + z.toNat

variable [NeZero m] [NeZero d]

def decode (v : ℕ) : Small m d :=
  if v < 4*m then .inl (Fin.ofNat' m (v/4),decide (v/2%2=1), decide (v%2=1))
  else .inr (Fin.ofNat' d ((v-4*m)/2), decide (v%2=1))

def lookup (code : ℕ) (u v : Small m d) : Small m d :=
  decode ((code >>> (5*(number u*(4*m+2*d)+number v)))%32)

def valid (m d : ℕ) [NeZero m] [NeZero d] (code : ℕ) : Prop :=
  ∀ x y : Small m d,
    lookup code x (lookup code x y) = y ∧
    (lookup code x y = y ↔ group y = group x) ∧
    (group x ≠ group y → lookup code (lookup code x y) x=y)

def unpack (code : ℕ) (h : valid m d code) :
    Frame (group (I := Fin m) (J := Fin d)) where
  mate := lookup code
  inv := fun x y => (h x y).1
  fixed := fun x y => (h x y).2.1
  meet := fun x y hx => ⟨lookup code x y,(h x y).2.2 hx⟩

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def table3 : ℕ :=
  0x8c1ee6b00331429409443ae307b9ac100e64a0612ac8a8c1ee6b0870054312cc5426307b9ac290620056a4a0c78c1ee6b02511d0050c8959a307b9ac3048312c0941d45008850996a4a06c73cf06c460390a15a928789ae8999031c031116a4a2110b1cd2bca6088e35a9286c220639e40a5404086f834e62916c8b9281840b60a30398a47a9cd40c4b501cd0c4e62920f4b0415a8697b980398a46c608514c9220f17316f834620808b2a127819ae629f118820391065a9ac2be2e4c0620816a49cc58c1e47358818820

theorem check3 : valid 3 3 table3 := by
  unfold valid
  decide +kernel

def table4 : ℕ :=
  0xad2728c0045a9ac11423438c93beb49ca30500eb63cc26a4612a08ead2728c0c8204071b94f1352562eb49ca302a467081c6621e26916aad2728c123118a47840c5a9cd41eb49ca300950220ced481cb531e6028c5485ee6b05489d1390c8b85480424657b9ac3065312e1589d5459c83121ee6b2a50428154e513254b09cc27b9aca548394409442656b00129046ad16a4a06e8c0ef94d8f38083a04b55a928989b1819d21186e79e320116a4a2140b2752b4a27182d3ce035a9287caa0652240b54c02502a487383ce62916eac4697a1809ac3170a92398a4aa9b040c4f5ba505022d0d4e6292934b1c16894b1d66984580398a47ca883152d72891920f09b175a3c6208128291ac59e3079ab472a72188203918b43e0a34e4e2c6ad4d062081ee5a8e6ad1259c9a48c18818820

theorem check4 : valid 4 3 table4 := by
  unfold valid
  decide +kernel

def table5 : ℕ :=
  0xef37ace2f6ad18049c4454c2d89603438cf5cbbcdeb38bdab40b0062acf2710626c1ea4a271ef37ace2f6ad1a81a8e0998b0149ec5862923bbcdeb38bdab4329641a0098c98e0cc50794edef37ace2f6ad0442a427581a3819c88c9537b3bcdeb38bdab4394824186a0302f9ba516c12bef37ace2f6ad1013b930308807ce2d1acac92bbcdeb38bdab4499ed8860519e6054982591c8ef37ace2f6ad0ab7209108e42340099bd8a69fbcdeb38bdab45bd43908a49c4e1481ac83906605a611d092ae728c00adf68eb5f1aa8c99e3c0c428850996f9ca30a0d3cae9bb15b1971efd4806b290ef72a728c2d512354eb2e1ce36d370e651122735039ca305dec17ef35ef01aa6185114e30a13124814b2dee6b206be36ae575dccc8b020e68062250eb77b9ace4cbace13d952db51e6058cd009769159ee6b33d91397a2311aea723240a11464ef1017b9ac3e3515eed4ade190b8b16808394e95d3e1cc9d6a4a182ddec6ee1a48486c01c5176a9b34fb85a928b3c3ccd4b788c4c805f331ecdee6e59696a4a2957039bc10a2938cf98201bed95c68915a9281e7ad3f296835e174e2a02702bf779e2d96a0ce629112d547064d0e6c920d583c562fb13eb9398a4eae3443d628c86c9b6b8c8389a5b61774e6292fa541ca0c251589ec1e71aaf514bf00d398a49db693262f534ab6408edd352c56d9e1d1dbcc62081e8496706114ec9db8ed2373577c92f56188205cc877a64e6a39733336ac3a5c535156c62082517358b520e67f7859ef59c5c96ad20918820

theorem check5 : valid 5 5 table5 := by
  unfold valid
  decide +kernel

end Houses

end SparseWH
