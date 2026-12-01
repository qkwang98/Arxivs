% -------------------- Identification --------------------

\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{myart}[2024/10/18 v0.0 My Article Class]

% -------------------- Preliminary Declarations --------------------

\newif\ifdraft@option
\newif\ifdebug@option
\newif\iflineno@option

% -------------------- Handle Options --------------------

\DeclareOption{draft}{
  \draft@optiontrue
  % \lineno@optiontrue
  \PassOptionsToClass{\CurrentOption}{amsart}
}
\DeclareOption{debug}{
  \debug@optiontrue
}
\DeclareOption{lineno}{
  \lineno@optiontrue
}

\DeclareOption*{\PassOptionsToClass{\CurrentOption}{amsart}}
\ProcessOptions

% -------------------- More Declarations --------------------

\LoadClass{amsart}[1996/10/24]

\RequirePackage{etoolbox}
\RequirePackage[dvipsnames]{xcolor}
\newcommand{\textred}[1]{\textcolor{red}{#1}}
\newcommand{\textblue}[1]{\textcolor{blue}{#1}}
% warning https://tex.stackexchange.com/a/334846
\newcommand{\alert}[1]{%
  \textred{#1}\ClassWarning{myart}{An alert is raised by the author
  on page \thepage}}

% geometry
\ifdebug@option
  \PassOptionsToPackage{showframe,verbose}{geometry}
\fi
\RequirePackage[
  xetex,papersize={6.5in, 9.45in},hmarginratio={1:1},
  scale={0.8, 0.9},% default 0.7, or (0.8, 0.9) in earlier versions
  includeheadfoot,
  % hmargin=2.5cm,vmargin=1cm,includeheadfoot,% geometry documentation
  ]{geometry}

% Mimicking line spacing of Adv. Math.
\RequirePackage{setspace}
\onehalfspacing
\setlength{\parskip}{0pt plus 2pt minus 1pt}% TODO: fix underfull vbox

% DONE: display linenumbers if draft
% TODO: lineno for abstract. But it seems like abstract is a box?
\iflineno@option
  \RequirePackage[mathlines, edtable]{lineno} % Need to load before csquotes

  \renewcommand{\linenumberfont}{\normalfont\scriptsize\sffamily}

  \linenumbers

  % http://mirrors.ctan.org/macros/latex/base/lthooks-doc.pdf
  % \let\oldmaketitle\maketitle
  % \renewcommand{\maketitle}{\nolinenumbers\oldmaketitle\linenumbers}
  \AddToHook{cmd/maketitle/before}{\nolinenumbers}
  \AddToHook{cmd/maketitle/after}{\linenumbers}

  % \let\oldtableofcontents\tableofcontents
  % \renewcommand{\tableofcontents}{\nolinenumbers\oldtableofcontents\linenumbers}
  \AddToHook{cmd/tableofcontents/before}{\nolinenumbers}
  \AddToHook{cmd/tableofcontents/after}{\linenumbers}

  % \let\oldtable\table
  % \let\oldendtable\endtable
  % \renewenvironment{table}
  %     {\par\nolinenumbers\oldtable}
  %     {\oldendtable\endnolinenumbers\par}
  \AddToHook{env/table/before}{\nolinenumbers}
  \AddToHook{env/table/after}{\linenumbers}

  \AddToHookWithArguments{cmd/myprintbibliography/before}{\nolinenumbers}
  % \AddToHookWithArguments{cmd/printbibliography/after}{\linenumbers}
\fi

% TODO: highlight placeholders but only raise warnings if not draft
\NewDocumentCommand{\placeholder}{s m}{%
  \IfBooleanTF#1%
    {\def\@placeholdertext{PLACEHOLDER: #2}}% If a star is seen
    {\def\@placeholdertext{PLACEHOLDER}}% If no star is seen
  % \textred{\MakeUppercase{PLACEHOLDER #1}}%
  \@placeholdertext%
  \ifx\ifdraft@option\ClassWarning{myart}{Check placeholder for #2}\fi}

\ifdraft@option\nocite{*}\fi% Always cite all if draft

% Show all labels if draft
% \ifdraft@option\AtEndPreamble{\RequirePackage[inline]{showlabels}}\fi

\endinput
