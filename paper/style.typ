#import "@preview/arkheion:0.1.3": arkheion

#let article(title: none, author: none, date: none, abstract: none, body) = {
  let keywords = ("restricted sumsets", "sumset sizes", "Nathanson’s Problem 5", "Lean 4")
  set document(date: date, keywords: keywords)
  show: arkheion.with(
    title: title, authors: ((name: author),),
    custom-authors: pad(top: 0.6em, align(center)[
      *#author* #link("https://orcid.org/0009-0006-9008-1888")[#box(height: 0.75em, baseline: 0.05em, image("orcid.svg"))] \
      Independent researcher, #link("mailto:lyofya@gmail.com", "lyofya@gmail.com")
    ]),
    abstract: abstract, keywords: keywords,
    date: date.display("[day] [month repr:long] [year]"),
  )
  show link: underline
  set math.equation(numbering: none)
  set text(hyphenate: true)
  set par(leading: 0.6em)
  show bibliography: set text(size: 10pt)
  show raw: set text(font: "DejaVu Sans Mono", size: 0.81em)
  show "-element": token => sym.wj + token
  show figure.where(kind: "result"): result => block(width: 100%, above: 1em, below: 1em, breakable: true)[
    #set align(left)
    #set par(justify: true)
    #strong[#result.supplement #result.counter.display(result.numbering)]#if result.caption != none [ (#result.caption.body)]. #emph(result.body)
  ]
  align(center, text(size: 9pt)[_2020 Mathematics Subject Classification._ Primary 11B13, Secondary 11B75.])
  body
}

#let result(kind) = (body, name: none) => figure(
  body, kind: "result", supplement: kind, numbering: "1", caption: name, outlined: false,
)
#let theorem = result([Theorem])
#let lemma = result([Lemma])
#let proposition = result([Proposition])
#let corollary = result([Corollary])
#let proof(body, of: none) = block(width: 100%, above: 0.8em, below: 1em)[
  #if of == none [_Proof._] else [_Proof of #ref(of)._] #body #h(1fr) #sym.square.stroked
]
#let rules = (top: 0.65pt, mid: 0.35pt)
