import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.InvariantQuotients

noncomputable section
namespace PadicSections
namespace G
namespace Kal
def mu {l : ℕ} [Fact l.Prime] {T : Type} [AddCommGroup T] (f : Tor l T → Kb l) (m : ℕ) (a : T) : Kb l :=
  (∑ᶠ t ∈ {t : Tor l T | t ^ l ^ m = 1}, f t * t.1 (-a)) / (cnt (Set.univ : Set (Tor l T)) m : Kb l)
end Kal
end G
end PadicSections
