package cps.plugin

import dotty.tools.dotc.core.Contexts.Context
import dotty.tools.dotc.core.Phases.Phase
import dotty.tools.dotc.plugins.ResearchPlugin
import dotty.tools.dotc.typer.TyperPhase

/** Scala 3 ResearchPlugin that replaces the standard TyperPhase with
 *  [[CpsTyperPhase]], installing [[CpsTyper]] for single-pass type-directed
 *  selective CPS conversion across the full Danvy-Filinski CPS hierarchy.
 */
class CpsPlugin extends ResearchPlugin:
  val name: String = "cps"
  val description: String =
    "Type-directed selective CPS transformation with full CPS hierarchy"

  override def init(
      options: List[String],
      plan: List[List[Phase]]
  )(using Context): List[List[Phase]] =
    plan.map { phaseGroup =>
      phaseGroup.map {
        case _: TyperPhase => new CpsTyperPhase
        case other         => other
      }
    }
