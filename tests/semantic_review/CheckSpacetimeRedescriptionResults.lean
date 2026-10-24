import PhysicsLogicConsumer.LightConePropagation

open PhysicsLogicConsumer.LightConePropagation
open PhysicsLogicConsumer.LightConePropagation.Redescription

example : ∀ chart event, decodedEvent ⟨chart, coordinates chart event⟩ = event :=
  decoded_coordinates
example : ∀ description, coordinates description.chart (decodedEvent description) =
    description.coordinate := coordinates_decoded_event
example : ∀ targetChart description event,
    (eventInterpretation targetChart).represents description event ↔
      decodedEvent description = event := represents_iff_decoded_event
example : ∀ targetChart first second,
    (eventInterpretation targetChart).SamePhysicalSituation first second ↔
      decodedEvent first = decodedEvent second := same_event_iff_equal_decoded_coordinates
example : ∀ targetChart squaredInterval,
    (intervalCovariance targetChart).NonvacuousLawCovariant squaredInterval :=
  the_fixed_boost_is_nonvacuously_covariant_in_either_chart
example : (eventInterpretation true).InterpretationBridge :=
  changing_the_chart_preserves_the_represented_event
example : (eventInterpretation true).SamePhysicalSituation
    ⟨false, (1, 0)⟩ ⟨true, (5 / 4, -3 / 4)⟩ ∧
      ((1, 0) : Event) ≠ (5 / 4, -3 / 4) :=
  a_passive_boost_describes_the_same_event_with_different_coordinates
example : (intervalCovariance false).NonvacuousLawCovariant 1 ∧
    (comparison false).reexpresses () ⟨false, (1, 0)⟩ ⟨false, (5 / 4, -3 / 4)⟩ ∧
    interval (1, 0) = 1 ∧ interval (5 / 4, -3 / 4) = 1 ∧
    (cone light).causallyReachable (0, 0) (1, 0) ∧
    (cone light).causallyReachable (0, 0) (5 / 4, -3 / 4) ∧
    ¬(eventInterpretation false).SamePhysicalSituation
      ⟨false, (1, 0)⟩ ⟨false, (5 / 4, -3 / 4)⟩ :=
  an_active_boost_preserves_the_future_interval_but_moves_the_event
example : ∀ targetChart,
    (eventInterpretation targetChart).InterpretationBridge ↔ targetChart = true :=
  the_interpretation_bridge_requires_changing_the_chart

#print axioms same_event_iff_equal_decoded_coordinates
#print axioms the_fixed_boost_is_nonvacuously_covariant_in_either_chart
#print axioms a_passive_boost_describes_the_same_event_with_different_coordinates
#print axioms an_active_boost_preserves_the_future_interval_but_moves_the_event
#print axioms the_interpretation_bridge_requires_changing_the_chart
