ThisBuild / scalaVersion := "3.7.3-RC1-bin-20250728-95b37a7-NIGHTLY"
ThisBuild / organization := "cps"
ThisBuild / version := "0.1.0-SNAPSHOT"

lazy val root = project
  .in(file("."))
  .aggregate(cpsLib, cpsPlugin, cpsSeparateLib, cpsTests, cpsNegTests)
  .settings(
    name := "scala3-cps-plugin",
    publish / skip := true
  )

lazy val cpsLib = project
  .in(file("cpsLib"))
  .settings(
    name := "cps-lib",
    scalacOptions ++= Seq("-deprecation", "-feature")
  )

lazy val cpsPlugin = project
  .in(file("cpsPlugin"))
  .settings(
    name := "cps-plugin",
    crossVersion := CrossVersion.full,
    libraryDependencies += "org.scala-lang" %% "scala3-compiler" % scalaVersion.value % Provided,
    scalacOptions ++= Seq("-deprecation", "-feature")
  )

/** Precompiled library compiled with the CPS plugin in its own compilation unit,
 *  consumed by `cpsTests` to verify separate compilation and TASTy round-tripping
 *  of opaque `CPS[M, A]`, inferred CPS return types, `@uncps`, `CPS2`/`CPS3`,
 *  and `Resettable` givens.
 */
lazy val cpsSeparateLib = project
  .in(file("cpsSeparateLib"))
  .dependsOn(cpsLib)
  .settings(
    name := "cps-separate-lib",
    publish / skip := true,
    Compile / scalacOptions ++= {
      val jar = (cpsPlugin / Compile / packageBin).value
      Seq(
        s"-Xplugin:${jar.getAbsolutePath}",
        "-Ycheck:all",
        "-deprecation",
        "-feature"
      )
    },
    Compile / compile := (Compile / compile).dependsOn(cpsPlugin / Compile / packageBin).value
  )

lazy val cpsTests = project
  .in(file("cpsTests"))
  .dependsOn(cpsLib, cpsSeparateLib)
  .settings(
    name := "cps-tests",
    publish / skip := true,
    Compile / scalacOptions ++= {
      val jar = (cpsPlugin / Compile / packageBin).value
      Seq(
        s"-Xplugin:${jar.getAbsolutePath}",
        "-Ycheck:all",
        "-deprecation",
        "-feature"
      )
    },
    Compile / compile := (Compile / compile).dependsOn(cpsPlugin / Compile / packageBin).value
  )

lazy val cpsNegTests = project
  .in(file("cpsNegTests"))
  .dependsOn(cpsLib)
  .settings(
    name := "cps-neg-tests",
    publish / skip := true,
    libraryDependencies += "org.scala-lang" %% "scala3-compiler" % scalaVersion.value,
    scalacOptions ++= Seq("-deprecation", "-feature"),
    Compile / run / fork := true,
    Compile / run / javaOptions ++= {
      val jar = (cpsPlugin / Compile / packageBin).value
      val cp = (cpsTests / Compile / dependencyClasspath).value.files
        .map(_.getAbsolutePath)
        .mkString(java.io.File.pathSeparator)
      Seq(
        s"-Dcps.plugin.jar=${jar.getAbsolutePath}",
        s"-Dcps.compile.cp=$cp"
      )
    },
    Compile / run := (Compile / run).dependsOn(cpsPlugin / Compile / packageBin).evaluated
  )
