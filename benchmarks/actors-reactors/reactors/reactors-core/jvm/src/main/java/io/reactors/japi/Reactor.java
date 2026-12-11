package io.reactors.japi;



import io.reactors.SysEvent;
import java.util.function.Consumer;



public abstract class Reactor<T> {
  private io.reactors.concurrent.Frame frame;
  private ReactorSystem system;
  private Connector<T> defaultConnector;

  public Reactor() {
    frame = io.reactors.Reactor$.MODULE$.currentFrame();
    system = ReactorSystem.from(frame.reactorSystem());

    // The Scala side only has Connector[_].
    @SuppressWarnings("unchecked")
    io.reactors.Connector<T> frameDefaultConnector =
      (io.reactors.Connector<T>) frame.defaultConnector();
    defaultConnector = new Connector<>(frameDefaultConnector);
  }

  public ReactorSystem system() {
    return system;
  }

  public long uid() {
    return frame.uid();
  }

  public Connector<T> main() {
    return defaultConnector;
  }

  public Events<SysEvent> sysEvents() {
    return new Events<>(frame.reactor().sysEvents());
  }

  private static class AnonymousReactor<T> extends Reactor<T> {
    public AnonymousReactor(Consumer<Reactor<T>> c) {
      c.accept(this);
    }
  }

  // A class literal cannot have type arguments, so this call is unchecked
  // however it is written.
  @SuppressWarnings("unchecked")
  public static <T> Proto<T> apply(Consumer<Reactor<T>> c) {
    return Proto.create(AnonymousReactor.class, c);
  }
}
