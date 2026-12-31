import GaussianModel.FormsAsCovers.Boundary.Leaf.GraphNeighbourhood
import GaussianModel.FormsAsCovers.Boundary.Main
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.PairSymmetries
import GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.EntryTimes

noncomputable section

namespace FormsAsCovers.Boundary.Leaf

open Filter Topology NumberField Grand Grand.𝔸 Grand.Limit FormsAsCovers.Graph
open FormsAsCovers.Infinity.Patch (Complexify IsComplex InPatch)
open FormsAsCovers.Tube (view reframe)

variable {n k : ℕ} [HasField n] {P : Type}

theorem isChains_smul [Divisors P] {c : P → Chain n} (h : IsChains c) (g : linearGL n) : IsChains fun p => g.1 • c p :=
  have U := Tests.Flat.IsUnits.smul ⟨h.2, h.3⟩ g.1
  ⟨fun p => (h.1 p).smul g.2, U.1, U.2⟩

@[reducible] def moved (I : PairPlaces n P) (g : linearGL n) (h : linearGL (base n)) (e : absDet h.1 = absDet g.1) : PairPlaces n P where
  toMeets := I.toMeets
  pair p := (pair p).move g h e
  chains := isChains_smul (PairPlaces.chains P) g
  dets := isChains_smul (PairPlaces.dets P) h
  exists_exponent m := let ⟨φ, e⟩ := PairPlaces.exists_exponent m; ⟨(g.1 • φ.1, h.1 • φ.2), fun p => by
    simp only [e, Pair.val, AddMonoidHom.coprod_apply, Pair.move_chain, Pair.move_det, Chain.smul_val, inv_smul_smul]⟩
  size conv := by
    obtain ⟨C, le⟩ := PairPlaces.size conv
    obtain ⟨D, -, bound : ∀ φ : Test _ ℝ, (h.1⁻¹ • φ).chebNorm ≤ _⟩ := (Operator.act h.1⁻¹).bound
    refine ⟨|C| * D, fun φ => ?_⟩
    simp only [Pair.move_det, Chain.smul_val]
    grw [le, mul_assoc, ← bound]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Test.chebNorm_nonneg _)

theorem exists_absDet [NeZero n] {r : ℝ} (p : 0 < r) : ∃ h : linearGL n, absDet h.1 = r :=
  have q := Real.rpow_pos_of_pos p (n : ℝ)⁻¹
  ⟨⟨_, scalar_mem_linearGL (idele (.mk0 _ q.ne') 1)⟩, by simp [absDet_scalar, inorm_idele, abs_of_pos q, Real.rpow_inv_natCast_pow p.le (NeZero.ne n)]⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

def OnPatch (K : Complexify n k) (δ : ℝ) : Prop := ∀ (P : Type) [PairPlaces n P], (∀ p : P, IsComplex K (view (pair p).chain 1)) →
  ∀ᶠ p in almost P, ∀ b κ, InPatch (view (pair p).chain 1) δ b → IsWeak (pair p).chain κ → IsWeak (pair p).det κ

variable {i : 𝓞 (Fld n)} {K : Complexify n k} {δ : ℝ} (hi : i * i = -1) (two : fdeg n = 2) (rot : K.rot = GraphBandOrders.acting n i) (pδ : 0 < δ) (on : OnPatch K δ)
  [I : PairPlaces n P] (planar : ∀ p : P, (pair p).chain.IsPlanar)
include hi two rot pδ on planar

end FormsAsCovers.Boundary.Leaf
