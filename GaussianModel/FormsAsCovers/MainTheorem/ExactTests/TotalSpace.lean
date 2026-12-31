import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.StripCover
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.GluedTest
import GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.Main
import GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.TotalSpaceSquare
import GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.BandIntersections

noncomputable section

namespace FormsAsCovers.Summit.Total

open Filter Topology NumberField FormsAsCovers.Infinity
open Grand (HasField Fld frank fdeg Arith resGL)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsGauss Pair)
open FormsAsCovers.Infinity.True (IsFamily IsSmoothCusp IsAllowed AreBandCutoffProfiles)
open FormsAsCovers.Tests.Cusp (weight)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Exact (TubeFamily Suite Positions Pulls graphOf)

variable {n k : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
  {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {v : {w : InfinitePlace (Fld n) // w.IsComplex}} {i : 𝓞 (Fld n)}

variable (ι) in
structure Bases.Suits (B : Bases n) : Prop where
  bases : ∃ t l, FormsAsCovers.Near.Copy.IsBases B.i B.K t l
  same : True.Tubes.Matches B.K ι

theorem exists_suits (hi : i * i = -1) (two : fdeg n = 2) (e : ∀ g a b, (ι g a b).2 v = g a b) : ∃ B : Bases n, B.Suits ι :=
  let ⟨i, K, t, l, hi, bases, same⟩ := True.Tubes.exists_bases hi two e
  let ⟨K', rot⟩ := FormsAsCovers.Boundary.Leaf.exists_acting (n := Graph.base n) (k := 1) hi two
  ⟨⟨i, hi, two, K, K', bases.rot, rot⟩, ⟨t, l, bases⟩, same⟩

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {X : Surface L n} (T : Total 𝓖 𝓗 X)

variable (k) in
abbrev moved : Positions T.P k → Pair n := Exact.moved k fun p => (T.place p).1

theorem eventually_moved : ∀ᶠ k in atTop, IsFamily (T.moved k) := Exact.eventually_family ⟨T.places.chains, T.places.dets, T.good⟩

theorem isPhased {N ε} {A : TubeFamily N (T.moved k) ε} (e : A.K = T.bases.K) : A.HasAlignedArguments T.bases.K' :=
  ⟨⟨_, T.bases.hi, T.bases.rot'⟩, T.ε, T.pos, T.δ₀, fun q => e ▸ Exact.scale_inPhasePairs T.bases.two (T.mem_pairs q.2) q.1⟩

variable (ι k) in
def HasContinuousTestFamilies (o : ℕ) : Prop := ∃ N₀ ≠ 0, ∀ N [NeZero N], N₀ ∣ N → ∀ {J : Type} [Fintype J] [Nonempty J] {μ : J → _} {φ : J → _},
  (∀ a, IsSmoothCusp ι N (μ a) (φ a) ∧ IsAllowed ι (μ a) (φ a)) → ∀ᶠ ε in 𝓝[>] 0, ∃ A : TubeFamily N (T.moved k) ε,
    ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ V, A.IsBand o ψ V ∧ ∀ κ, ∃ S : Suite A V (fun a => weight N (φ a) (ρ ·)) o κ,
      ∀ a, (S.ζ a).HasSmallDefect (T.moved k) V S.H S.Z κ ∧
        (S.ζ a).HasGraphs (T.moved k) (fun q => (T.moved k q).chain.z) V (fun q => graphOf T.bases.K' (T.moved k q).det) S.H S.Z κ (frank n - 1)

theorem hasCalmSuites (suits : T.bases.Suits ι) (family : IsFamily (T.moved k)) (o : ℕ) : T.HasContinuousTestFamilies k ι o := by
  obtain ⟨⟨t, l, bases⟩, same⟩ := suits
  obtain ⟨N₀, ne, h⟩ := Exact.exists_band_classes T.bases.hi T.bases.two T.rank (same.entry ⟨Classical.ofNonempty, same.complex.1 _⟩) family bases same o
  obtain ⟨M, h⟩ := eventually_atTop.1 h
  refine ⟨N₀ * (M + 1), by positivity, fun N _ dvd J _ _ μ φ form => ?_⟩
  filter_upwards [h N (M.le_succ.trans (Nat.le_of_dvd (NeZero.pos N) (dvd_of_mul_left_dvd dvd))) form] with ε ⟨A, eq, h⟩
  exact ⟨A, h.mono fun _ h _ _ pro => (h pro).imp fun _ => .imp_right fun h κ => (h κ).imp fun _ h a => 
    (h a (dvd_of_mul_right_dvd dvd)).imp_right (· _ (T.isPhased eq.2.2))⟩

variable (k) in
def translate (s : ℝ) (g : Special n) : T.P × ℝ → Positions T.P k × ℝ := Prod.map (Exact.place k s <| g • ·) id

@[simp] theorem translate_one (s) : T.translate k s 1 = Prod.map (Exact.place k s) id := by simp [translate]

theorem pulls_translate (s g) : Pulls (T.translate k s g) := ((Exact.pulls_place s).comp (σ := (g • · : T.P → T.P)) fun _ => T.moves.convex g).map

theorem moved_translate (s g x) : (T.moved k (T.translate k s g x).1).chain = resGL n g.toGL • (T.moved k (T.translate k s 1 x).1).chain ∧
    (T.moved k (T.translate k s g x).1).det = (T.moved k (T.translate k s 1 x).1).det :=
  Exact.scale_moved (p := (T.place ((1 : Special n) • x.1)).1) (q := (T.place (g • x.1)).1) s (by simp [T.moves.eq]) (by simp [T.moves.eq])

end FormsAsCovers.Summit.Total
