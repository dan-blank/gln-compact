import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.TestSheaves

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {R T : ℕ → Frame Ω G P} {β γ : ℕ → Profile G} (s : IsStem 𝓕 R γ) {Y : ℕ → Sys Ω} {p : ℕ → Sys Ω × ℝ} {Q : ℕ → Set Site}

variable (𝓕 p) in
abbrev weight (n : ℕ) : ℝ := (p n).2 * 𝓕.unit n ^ 2

variable (Y p) in
structure Rooted where
  copy : Copy v.variety
  null : ℕ → Ω.Sub Unit
  pos (n) : 0 < weight 𝓕 p n
  off : copy.Off s.copy.sites
  sys_eq : ∀ᶠ n in 𝓕.𝒰, copy.sys n = (p n).1 * Y n
  mild : 𝓕.Mild copy.sys
  equivalent : 𝓕.Equivalent copy.sys Y
  le (n) : null n ≤ (s.copy.mul copy).source n
  on_null (n) : On ((s.copy.mul copy).sites n) (null n)
  filled : 𝓕.Filled (s.copy.rank * copy.rank) (weight 𝓕 p) (s.copy.mul copy).source (s.copy.mul copy).kernel
  relations : 𝓕.Relations (s.copy.rank * copy.rank) (weight 𝓕 p) (s.copy.mul copy).source (s.copy.mul copy).kernel null

namespace Rooted

variable {s} (r : Rooted s Y p)

@[simps] def root (n : ℕ) : Root Ω G P :=
  ⟨R n, (s.copy.mul r.copy).source n, r.null n, (s.copy.mul r.copy).sites n, weight 𝓕 p n * (s.copy.rank n * r.copy.rank n)⟩

theorem size : ∃ C, ∀ᶠ n in 𝓕.𝒰, exc (r.root n).source (r.root n).null ≤ C * (r.root n).unit :=
  ⟨1 + _, (r.relations.corank 1 one_pos).mono fun _ h => (sub_le_iff_le_add.1 h).trans_eq (add_mul ..).symm⟩

variable (T β) in
def Fills : Prop := 𝓕.Filled (s.copy.rank * (fun n => rk (T n).space) * r.copy.rank) (weight 𝓕 p)
  (fun n => (R n).D (T n) (β n) ⊓ r.copy.source n) (s.copy.mul r.copy).kernel

variable {h a : ℕ} (X : TestSheafData 𝓕 h R β) (o : r.copy.Off X.sites) (l : a ≤ h) (f : r.Fills (X.frame a) β)
include o l f

end Rooted

end

end SteinbergRankThree.Picard.Modules.Flat
