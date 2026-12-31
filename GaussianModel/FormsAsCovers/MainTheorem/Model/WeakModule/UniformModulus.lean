import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Quotient

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix

variable {P F : Type} [Divisors P] [OpField F] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b u Q : Deg H} {G : Degrees H} {t : ℝ} {n : Deg H → ℕ}
  {y : Subring.center Y.Ring}

local notation "𝐡" => Tests.Space.polar H

namespace Rows
variable (R : Rows F G n Y.all.sec) (Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (n a) → F))

structure Steady (u : Deg H) (y : Subring.center Y.Ring) : Prop where
  isConvex : IsConvex u.1
  sec : y.1 ∈ Y.all.sec u
  inv {a : Deg H} : G a → ∃ W : Matrix (Fin (n a)) (Fin (n (a + u))) F, W * R.act a (a + u) y = R.act a a 1 ∧ R.act a (a + u) y * W = R.act (a + u) (a + u) 1
  mem {a : Deg H} {v : Fin (n a) → F} : G a → R.act a (a + u) y *ᵥ v ∈ Z (a + u) → R.act a a 1 *ᵥ v ∈ Z a

end Rows

namespace Action
variable [Consts Y.C F] {A : Action G (emb Y.C F)} {Z Z' : ∀ a, Submodule Fᵐᵒᵖ (Fin (A.n a) → F)} (k : A.IsSub Z) (k' : A.IsSub Z') (cv : ∀ {a}, G a → IsConvex a.1) (big : X.IsBig H)

variable (A Z Z') {Y' : X.Over} (φ : F →+* Y'.C) (N : Rows Y'.C G A.n Y'.all.sec)

structure Near (Q : Deg H) (S : Finset (Deg H)) (η : ℝ) (ω : ℝ → ℝ) extends Flag F A.n where
  old : toFlag.In A.R
  new : (toFlag.map φ).In N
  others {S : Type} [Ring S] {E : Tests.Filtration (convex P) d S} {N : Rows Y'.C G A.n E.sec} : A.Follows φ N → (toFlag.map φ).In N
  const (a : Deg H) (c) : new.rows.act a a (Y'.const c) = ev (UltraPower.mk late c) • new.rows.act a a 1
  low (a : Deg H) : G a → Z a ≤ Mx.img (E a)
  high (a : Deg H) : Mx.img (W a) ≤ Z' a
  step {a : Deg H} {s : Y.Ring} : a ∈ S → s ∈ Y.all.sec Q → Rk ((Mx.img (E a)).map (Mx.lin (A.R.act a (a + Q) s))) (Z (a + Q)) ≤ .ofReal η ∧
    (Z' a).map (Mx.lin (A.R.act a (a + Q) s)) ≤ Mx.img (W (a + Q))
  kernels {a u v : Deg H} {y z : Subring.center Y.Ring} {θ r : ℝ} : a ∈ S → θ ∈ Set.Ioc 0 1 → A.R.Steady Z u y → A.R.Steady Z v z →
    N.Kernels (a + u) (θ • Q + v) r → new.rows.Kernels (a + u) (θ • Q + v) (r + ω θ)
  bijective {a u : Deg H} {y : Subring.center Y.Ring} : G a → A.R.Steady Z u y → A.R.Steady Z' u y →
    Mx.rk (old.rows.act a (a + u) y) = old.rows.dim a ∧ Mx.rk (old.rows.act a (a + u) y) = old.rows.dim (a + u)

variable {A Z Z' φ N}

end Action

end FormsAsCovers.Summit.Weak
