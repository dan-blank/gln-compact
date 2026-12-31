import GaussianModel.FormsAsCovers.NearClass.Archimedean.ClosedForms

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X)

noncomputable section

variable {P κ : Type} [Fintype κ] {Y : Space P} {n m l : ℕ} {F : Setup Y} {A : Norm.Atlas n F.toFibre} {z τ W D v : P → ℝ} {u : κ → P → ℝ}
  {π : Patches P} {a : ℕ → ℝ} {K L ε : ℝ}

variable (Y z W L) in
def shallow : Ideal (Poly P) := ⨅ G : {G : P → ℝ // ∀ p, 0 < G p → 0 < W p → L * z p ≤ W p}, Y.null G

theorem X_mem_shallow (d : v ∈ Y.Div) (h : ∀ p, (0 < W p → L * z p ≤ W p) → v p = 0) : X v ∈ shallow Y z W L :=
  Ideal.mem_iInf.2 fun G => cls_eq_zero.1 ((Space.cls_congr (v := 0) fun p q => h p (G.2 p q)).trans Space.cls_zero)

omit [Fintype κ] in
theorem Tidy.trim_zero (t : Tidy F τ W D u π a) {p} (h : 0 < W p → (2 * l + 4) * F.z p ≤ W p) : trim F.z W D l p = 0 :=
  le_antisymm ((le_or_gt (W p) 0).elim (fun x => (min_le_left ..).trans ((t.le p).trans (max_le x le_rfl)))
    fun x => (min_le_right ..).trans (max_le (sub_nonpos.2 (h x)) le_rfl)) (t.trim_nonneg l p)

variable (F τ W D u π K) in
structure IsCorrection (B ε : ℝ) (l N : ℕ) (ζ : Poly P) : Prop where
  mem : ζ ∈ F.polys
  null : ζ ∈ shallow Y F.z W (2 * l + 4)
  sloped : Sloped F K (W ⊔ 0) (ζ + π.upto D N) B
  deep (U) : IsFinite F τ U → (∀ᶠ p in U, 0 < (W - (l : ℝ) • F.z) p) → ‖F.cls (F.near F.z U) ζ‖ ≤ ε
  based (U) : IsFinite F τ U → (∀ᶠ p in U, 0 < (((l + 1 : ℝ) • F.z - W) ⊓ W) p) → Based F U (Option.elim · D u) (ζ + π.upto D N) B ε

theorem Based.mono {U ζ a b c d} (h : Based F U u ζ a b) (l : a ≤ c) (k : b ≤ d) : Based F U u ζ c d :=
  h.imp fun _ h => ⟨fun i => ⟨(h.1 i).1, (h.1 i).2.trans l⟩, h.2.trans k⟩

end
end FormsAsCovers.Near.Arch
