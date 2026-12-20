-- trureturing-ref: ac9e436eccdb4b05cfa513edbd046ccba65a282e
import Target
import CographAdjacency

theorem wishpool_solution : wishpool_target_prop := by
  intro n G hn hpath
  obtain ⟨T, hT⟩ :=
    MannaMandalTuraCographAdjacencyIntegrality.cotree_represents_of_no_path G hn hpath
  exact ⟨fun hi => ⟨T, hT, (T.adjacency_certificate hT).mp hi⟩,
    fun ⟨S, hS, hc⟩ => (S.adjacency_certificate hS).mpr hc⟩
