package cps.plugin

import dotty.tools.dotc.CompilationUnit
import dotty.tools.dotc.core.Contexts.*
import dotty.tools.dotc.typer.TyperPhase

/** Custom TyperPhase that installs [[CpsTyper]] on the context before
 *  indexing (`enterSyms`) and typechecking (`typeCheck`) so both `Namer`
 *  completers and `Typer` use [[CpsTyper]].
 */
class CpsTyperPhase extends TyperPhase:
  override def runOn(units: List[CompilationUnit])(using Context): List[CompilationUnit] =
    val cpsCtx = ctx.fresh.setTyper(new CpsTyper)
    super.runOn(units)(using cpsCtx)
